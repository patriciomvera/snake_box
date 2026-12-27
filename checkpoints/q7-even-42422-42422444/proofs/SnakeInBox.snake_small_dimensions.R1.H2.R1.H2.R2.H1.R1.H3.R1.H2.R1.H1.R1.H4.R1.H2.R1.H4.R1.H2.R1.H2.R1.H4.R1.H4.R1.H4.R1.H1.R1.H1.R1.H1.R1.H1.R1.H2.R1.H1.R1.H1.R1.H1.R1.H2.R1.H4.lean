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
private def s27817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 688139) (lf 57349) (lf 57349)) (node (lf 58827831894059) (lf 9150593952646429409308) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 123151745466422) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 7453223277486374420500) (lf 2007229) (lf 2007229))) (node (node (lf 112710479126669) (lf 5771804683) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 13422461000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101304989) (lf 1026930673317609544) (lf 15101304989) (lf 15101304989)) (node (lf 3522841) (lf 8781415875692177211418) (lf 3522841) (lf 3522841))) (node (node (lf 702645114753925252) (lf 1008926169741606923) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953575599) (lf 1116987273641377836) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 909811795379175450) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 7453367404769078444074) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 864774697110732824) (lf 4228128799) (lf 4228128799)) (node (lf 113812943986883) (lf 109956934729780) (lf 113812943986883) (lf 113812943986883)) (node (lf 860209) (lf 7231817308207136849932) (lf 860209) (lf 860209)) (lf 3449251))) (node (node (node (lf 1597587) (lf 918828887084204043) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 136350985551916) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1116994970223034426) (lf 6107603027) (lf 6107603027)) (node (lf 140753998954686) (lf 972886381095862292) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1187979) (lf 900825483422728203) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 704596) (lf 12550824099) (lf 12550824099)) (node (lf 1843297) (lf 9150611993433217990732) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 1044942872669356064) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768341) (lf 1117019160754192486) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620231119024) (lf 8412634126500250615852) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121032807) (lf 101166881923120) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 8781560002974881234992) (lf 3539285) (lf 3539285))) (node (node (lf 53328528777241) (lf 1026904284635775000) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564270279) (lf 7114227764) (lf 14564270279) (lf 14564270279)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267)) (lf 10200743947))) (node (node (node (lf 13221601413) (lf 102258474123275) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 13422362678) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 1026926274868314176) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 7453250300183650320406) (lf 3293443) (lf 3293443))) (node (node (lf 270353) (lf 1117002668079775816) (lf 270353) (lf 270353)) (node (lf 16644571321) (lf 14630600794) (lf 16644571321) (lf 16644571321)) (node (lf 7181459523) (lf 125351439925332) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 882806693040783396) (lf 3375413) (lf 3375413))) (node (node (lf 102815008792731) (lf 109961363914776) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 9150566939844758159404) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 134704671539270) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342687) (lf 7453367415764194721854) (lf 3342687) (lf 3342687))) (node (node (lf 15235063971) (lf 125354795368476) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 1117019159478976564) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023543) (lf 7453376395475658784780) (lf 2023543) (lf 2023543)) (lf 774704900767711243))) (node (node (node (lf 352267) (lf 125351036878859) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 123157785346106) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844702937114) (lf 8265060189303468556360) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 855768595756744730) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 123151745449991) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844155546) (lf 918828887084269612) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076771388835266596) (lf 9150621008329054142554) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 882806693175001126) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305635348) (lf 9150359763266782461976) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 112713432342661) (lf 918836583665713204) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315497005) (lf 828743704692031500) (lf 7315497005) (lf 7315497005)) (lf 3441003)) (node (node (lf 125355869642914) (lf 1116978477548339228) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472097464460) (lf 1008916274136809526) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303956185273) (lf 7010456383720266088468) (lf 141303956185273) (lf 141303956185273)) (lf 1035913685531148316)))) (node (node (node (node (lf 286731) (lf 15033524320) (lf 286731) (lf 286731)) (node (lf 90068884532267570048622602) (lf 11543167020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1071978770998051014) (lf 136347495612470) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153055660864929980) (lf 972868788909555732) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 112711552835717) (lf 126453166161974) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 125357748158536) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690034767) (lf 112155958083660) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 7453340374375221149722) (lf 3277083) (lf 3277083))) (node (node (lf 85772108734596) (lf 119856096428122) (lf 85772108734596) (lf 85772108734596)) (node (lf 864796144299262110) (lf 8043645201829859950636) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407277777063) (lf 1103489671851704356) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342667) (lf 909828291610361904) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 900803494129762328) (lf 6375596059) (lf 6375596059)) (node (lf 126457260597442) (lf 109958276907060) (lf 126457260597442) (lf 126457260597442)) (node (lf 1007735) (lf 747674506507845644) (lf 1007735) (lf 1007735)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 94563771711499) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 13422362676) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1026922976736215098) (lf 6107586627) (lf 6107586627)) (node (lf 2105569) (lf 7453178242589612261398) (lf 2105569) (lf 2105569))) (node (node (lf 1302667) (lf 105562445086784) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 15435874388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 141302345490649) (lf 123151745466452) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162411) (lf 1071967769371164704) (lf 3162411) (lf 3162411))) (node (node (lf 12416393367) (lf 6346382606463792283672) (lf 12416393367) (lf 12416393367)) (node (lf 5033746499) (lf 981879282807242796) (lf 5033746499) (lf 5033746499)) (node (lf 8121032777) (lf 134703329247300) (lf 8121032777) (lf 8121032777)) (node (lf 3490135) (lf 909834889216999492) (lf 3490135) (lf 3490135))) (node (node (lf 87046200935750735069642768) (lf 1116976278525526040) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638012101) (lf 125351037157428) (lf 15638012101) (lf 15638012101)) (node (lf 2023635) (lf 8560054939110678544396) (lf 2023635) (lf 2023635)) (lf 837753097467133963))) (node (node (node (lf 188423) (lf 109955995041803) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 14630469686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136904298930377) (lf 1026926274868330560) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251))) (node (node (lf 1450129) (lf 112159514869836) (lf 1450129) (lf 1450129)) (node (lf 34638576050203) (lf 15033253984) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 1026940568519524438) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 972885282657959972) (lf 3506485) (lf 3506485))) (node (node (lf 120409073885339) (lf 119856968712216) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 1035922479409578028) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261412394) (lf 134705745428584) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490145) (lf 8781560010671462629438) (lf 3490145) (lf 3490145))) (node (node (lf 12013887651) (lf 774704901304713244) (lf 12013887651) (lf 12013887651)) (node (lf 5167996997) (lf 1026922976333217846) (lf 5167996997) (lf 5167996997)) (node (lf 7986798679) (lf 8191264172823892541452) (lf 7986798679) (lf 7986798679)) (lf 85765531074571))) (node (node (node (lf 1400971) (lf 136347495333899) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066955) (lf 9150503904843137646664) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 118757590827034) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 126453166162004) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 1008900880973856812) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 9150621013826612281444) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193))) (node (node (lf 86322065875085) (lf 83568521281560) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 900825483422728244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307430383788) (lf 7453151215494289850380) (lf 130307430383788) (lf 130307430383788)) (lf 3408241)) (node (node (lf 56628540203047) (lf 1026906483658768412) (lf 56628540203047) (lf 56628540203047)) (node (lf 647243) (lf 112155823800374) (lf 647243) (lf 647243)) (node (lf 9445854497302812229816) (lf 972862191839690772) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116978478823964700)))) (node (node (node (node (lf 1138821) (lf 868363) (lf 1138821) (lf 1138821)) (node (lf 102816082649251) (lf 112161729380396) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510190665) (lf 123152416636982) (lf 6510190665) (lf 6510190665)) (node (lf 17248936159) (lf 882806691967041556) (lf 17248936159) (lf 17248936159))) (node (node (lf 7527046280383705464964) (lf 918836583665713163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 13690896460) (lf 105564995944592) (lf 105564995944592)) (node (lf 12913153249393756454942) (lf 112157300277324) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 101166210138144) (lf 3473693) (lf 3473693))) (node (node (lf 84023517438318590189256710) (lf 123154631311456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926223028256) (lf 7527172396562072010796) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394310) (lf 101166210785318) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 7453367408067613327408) (lf 3244369) (lf 3244369))) (node (node (lf 10671579287) (lf 8265060162915189489688) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 981896874993221684) (lf 4899528773) (lf 4899528773)) (node (lf 1007715) (lf 891789696731185164) (lf 1007715) (lf 1007715)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 1008900880973791243) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 14630469684) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119860928987282) (lf 900825485704495168) (lf 119860928987282) (lf 119860928987282)) (node (lf 17248821441) (lf 118757322391574) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695903) (lf 109960491597896) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 15033172054) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 140752589668572) (lf 1008926169741606996) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309867) (lf 828755800930730020) (lf 3309867) (lf 3309867))) (node (node (lf 119309428007061) (lf 8412417942723020161048) (lf 119309428007061) (lf 119309428007061)) (node (lf 14161584323) (lf 1116987273641623596) (lf 14161584323) (lf 14161584323)) (node (lf 136904835899593) (lf 134705745166440) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440987) (lf 118760544862278) (lf 3440987) (lf 3440987))) (node (node (lf 87046201075363972785569808) (lf 102265050841116) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 58829979623499) (lf 1026940568519524404) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 882806691430170636) (lf 1728691) (lf 1728691)) (lf 83572212531224))) (node (node (node (lf 10201727108) (lf 5637570571) (lf 10201727108) (lf 10201727108)) (node (lf 3288719403) (lf 868406) (lf 3288719403) (lf 3288719403)) (node (lf 136354476007624) (lf 8412697187890150195264) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 8560172038198548529174) (lf 3178765) (lf 3178765))) (node (node (lf 3422724115) (lf 112157300195335) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957843482) (lf 136354743648356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 1117015860944044118) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 972888581192892452) (lf 3522871) (lf 3522871))) (node (node (lf 8043492070650799079562) (lf 10201415704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021381) (lf 112155286749236) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315742821) (lf 1103512766159634536) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 1071975471724216388) (lf 3391845) (lf 3391845))) (node (node (lf 29140078338083) (lf 774704903452196892) (lf 29140078338083) (lf 29140078338083)) (node (lf 12249124496039062568972) (lf 981890277923356726) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712130791) (lf 5682272796012252938260) (lf 16712130791) (lf 16712130791)) (lf 918820095219302428))) (node (node (node (lf 42333143932933) (lf 105557411676171) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452267) (lf 12885606464) (lf 16040452267) (lf 16040452267)) (node (lf 999920078253867210) (lf 1117002666804412488) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 828753601236353050) (lf 3162391) (lf 3162391))) (node (node (lf 46732801155093) (lf 136348770959444) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 1116987273641361452) (lf 12684992669) (lf 12684992669)) (node (lf 9003074083391570215076) (lf 134702523645972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 972888581327110182) (lf 3522881) (lf 3522881))) (node (node (lf 990878240020267148) (lf 918817891968008216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026932878649892996) (lf 981890277923356724) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927759) (lf 8781316788803793485836) (lf 7449927759) (lf 7449927759)) (lf 3391859)) (node (node (lf 127005338427555) (lf 7379562406379015110684) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214727) (lf 1117004865827602486) (lf 5302214727) (lf 5302214727)) (node (lf 1007725) (lf 855765297221861396) (lf 1007725) (lf 1007725)) (lf 1138740)))) (node (node (node (node (lf 1204363) (lf 94561490010123) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 123156845821996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 794641) (lf 136347495776310) (lf 794641) (lf 794641)) (node (lf 16577716415) (lf 1044936278552674324) (lf 16577716415) (lf 16577716415))) (node (node (lf 385041) (lf 981886979388424203) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 125358016593996) (lf 3557187619) (lf 3557187619)) (node (lf 15101321375) (lf 9150566957436944203852) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 909823886718533664) (lf 3211553) (lf 3211553))) (node (node (lf 10201784466) (lf 125351439925259) (lf 10201784466) (lf 10201784466)) (node (lf 141300197695665) (lf 900814490588217388) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 1103509463195516966) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 972886382974910512) (lf 3391829) (lf 3391829))) (node (node (lf 14966579351) (lf 981868287690965016) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 5772050484) (lf 119310502125765) (lf 119310502125765)) (node (lf 811059) (lf 7231862344203410636812) (lf 811059) (lf 811059)) (lf 3539325))) (node (node (node (lf 1351813) (lf 1116987273641295879) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 868404) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 9150503900445091135552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3219847) (lf 828753600967917590) (lf 3219847) (lf 3219847))) (node (node (lf 2214731789) (lf 1026930672914726923) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 16643981398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 1035951066443415636) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 828759099465662500) (lf 3522861) (lf 3522861))) (node (node (lf 50031738724379) (lf 10200973336) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 94565114232876) (lf 15235342531) (lf 15235342531)) (node (lf 1117020816129425608) (lf 1103509464806129726) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162463) (lf 1044946176573243466) (lf 3162463) (lf 3162463))) (node (node (lf 2886000675) (lf 10469670940) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 1117015860944044084) (lf 113813212455107) (lf 113813212455107)) (node (lf 958549) (lf 7305793435686459179020) (lf 958549) (lf 958549)) (lf 1008889885857349643))) (node (node (node (lf 13423018128) (lf 119852807651335) (lf 13423018128) (lf 13423018128)) (node (lf 3154468903) (lf 112162668904506) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 9150593972437638709312) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 1071975468637208598) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 94561624293420) (lf 105015911211163) (lf 105015911211163)) (node (lf 55531981545509) (lf 136347495776342) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473723) (lf 972870989140803622) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236565) (lf 774702704428941336) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342723) (lf 123151745204276) (lf 112713432342723) (lf 112713432342723)) (node (lf 893005) (lf 6051198665889813790732) (lf 893005) (lf 893005)) (node (lf 3539301) (lf 999917878088810570) (lf 3539301) (lf 3539301))) (node (node (lf 55528894275589) (lf 9150359765465805717532) (lf 55528894275589) (lf 55528894275589)) (node (lf 130305886822541) (lf 1116998268757737526) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693419988264583272) (lf 972859992816402452) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 85771235803164))) (node (node (node (lf 81000834017446539126980612) (lf 112155286749191) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 9150566955237920948296) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 7010528444612839030810) (lf 3293463) (lf 3293463))) (node (node (lf 83418980732527781374738436) (lf 123154631229526) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96111964126363120197550110) (lf 94563771793452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 134704671146006) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 7453277332776530870314) (lf 3227973) (lf 3227973))) (node (node (lf 990895282651824268) (lf 1008889885857595416) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 56630687948871) (lf 105560230330420) (lf 56630687948871) (lf 56630687948871)) (node (lf 909417) (lf 6125012663782550487052) (lf 909417) (lf 909417)) (lf 3252619)) (node (node (lf 15436464295) (lf 9150503880653881835548) (lf 15436464295) (lf 15436464295)) (node (lf 7449731143) (lf 125351037141046) (lf 7449731143) (lf 7449731143)) (node (lf 2105565) (lf 118757188173844) (lf 2105565) (lf 2105565)) (lf 13422362635))))) (node (node (node (node (node (lf 155653) (lf 1138772) (lf 155653) (lf 155653)) (node (lf 58827831861283) (lf 1026906484061798428) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 125351037157430) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 972867689397911572) (lf 1941725) (lf 1941725))) (node (node (lf 112711552868493) (lf 9328836662) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 13422477384) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832738461) (lf 9150611991234194735176) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 7453277323980437848090) (lf 3162395) (lf 3162395))) (node (node (lf 85772108734610) (lf 1008926172627337306) (lf 85772108734610) (lf 85772108734610)) (node (lf 12953575583) (lf 7527136367765052981292) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798918) (lf 1103509462390210586) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 7453376411968333201450) (lf 3342663) (lf 3342663))) (node (node (lf 6375612447) (lf 8043645190834743672856) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 981894675969933364) (lf 127007486189767) (lf 127007486189767)) (node (lf 1657385143260479536) (lf 7305604284502109274124) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3473785))) (node (node (node (lf 1597603) (lf 918828891312324652) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 442420) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 8412697184591615311930) (lf 5704933443) (lf 5704933443)) (node (lf 140753462083774) (lf 972888580119150612) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1302673) (lf 918839882200645639) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 14630469716) (lf 12550824083) (lf 12550824083)) (node (lf 6510338081) (lf 1035940071595622476) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 118760543928352) (lf 3227943) (lf 3227943))) (node (node (lf 1261025489527685140) (lf 136347495776267) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1153027620096901296) (lf 918828889097732140) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274569) (lf 134704671359024) (lf 7047274569) (lf 7047274569)) (node (lf 3359063) (lf 1044953872617766960) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293661) (lf 8412697165899917639704) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012103) (lf 136347495596084) (lf 15638012103) (lf 15638012103)) (node (lf 2007251) (lf 7453232280287582666764) (lf 2007251) (lf 2007251)) (lf 774702701744422923))) (node (node (node (lf 11074183301) (lf 102263909990452) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 13690830902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104422856248672326) (lf 105560230494272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 7453277321781414592534) (lf 3318163) (lf 3318163))) (node (node (lf 401425) (lf 112155823800331) (lf 401425) (lf 401425)) (node (lf 16644513944) (lf 136354072559706) (lf 16644513944) (lf 16644513944)) (node (lf 7181459491) (lf 1117018059967332436) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 909828290805055524) (lf 3391797) (lf 3391797))) (node (node (lf 120407194837147) (lf 112160387203096) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412128323) (lf 1008900881645305900) (lf 46734412128323) (lf 46734412128323)) (node (lf 61030076604459) (lf 1103509465343000646) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 7453376422963449479230) (lf 3375457) (lf 3375457))) (node (node (lf 11476983971) (lf 126454307012636) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 136347495776308) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147495) (lf 972886380558991372) (lf 8121147495) (lf 8121147495)) (lf 774704907143184412))) (node (node (node (lf 614411) (lf 125353654517812) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (node (lf 12765696388194831515674) (lf 8412634141893413404744) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 882790193923620890) (lf 3260687) (lf 3260687))) (node (node (lf 14161207443) (lf 123151745449995) (lf 14161207443) (lf 14161207443)) (node (lf 846779546229620890) (lf 94563637559340) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304034852) (lf 1117012562409242714) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309887) (lf 891813892429758502) (lf 3309887) (lf 3309887))) (node (node (lf 1279039888305635340) (lf 83566508015640) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907571875973) (lf 1026922976333217844) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941)) (lf 3457387)) (node (node (lf 1026915284114751620) (lf 864776894657511452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 1026930672914726966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835801273) (lf 7231817312605183361044) (lf 136904835801273) (lf 136904835801273)) (lf 85769020735499)))) (node (node (node (node (lf 286739) (lf 15301959780) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 102266124582956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510207053) (lf 1008926169741606966) (lf 6510207053) (lf 6510207053)) (node (lf 17249001711) (lf 6494019607249497178132) (lf 17249001711) (lf 17249001711))) (node (node (lf 112711552966797) (lf 9329000502) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 126457259802696) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690034719) (lf 1008918473160163404) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 972886381498515482) (lf 3293467) (lf 3293467))) (node (node (lf 47832447000599) (lf 1117012563684425818) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581121) (lf 8486367059599694495788) (lf 1581121) (lf 1581121)) (node (lf 135805324288199) (lf 134704671260708) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 999900284157935664) (lf 3490125) (lf 3490125))) (node (node (lf 4228112407) (lf 8043681219631762702360) (lf 4228112407) (lf 4228112407)) (node (lf 126457663258823) (lf 1117002666804314164) (lf 126457663258823) (lf 126457663258823)) (node (lf 974947) (lf 765688905285763084) (lf 974947) (lf 974947)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 94567328825388) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 13690830900) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586579) (lf 1116994970223198266) (lf 6107586579) (lf 6107586579)) (node (lf 2105537) (lf 792716001010778134) (lf 2105537) (lf 2105537))) (node (node (lf 1433739) (lf 105558888153099) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 868436) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1153045214564942040) (lf 125351037157460) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195179) (lf 127557845188640) (lf 3195179) (lf 3195179))) (node (node (lf 14563877015) (lf 702645108377616408) (lf 14563877015) (lf 14563877015)) (node (lf 97322144410151951708749891) (lf 1008900880974118956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136904835916005) (lf 16443441336) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539287) (lf 118760410644548) (lf 3539287) (lf 3539287))) (node (node (lf 87046201075363972919820312) (lf 94568469331996) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 15638143177) (lf 7114244148) (lf 15638143177) (lf 15638143177)) (node (lf 2023603) (lf 828759097855049740) (lf 2023603) (lf 2023603)) (lf 864774695634010123))) (node (node (node (lf 319495) (lf 109960491499572) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 15033172022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709622395033) (lf 105560230510656) (lf 123709622395033) (lf 123709622395033)) (node (lf 3482023) (lf 7453340372176197894166) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 981896874993221643) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 136354475212896) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 119853881704534) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 8560172045895129923620) (lf 3522869) (lf 3522869))) (node (node (lf 102815008776339) (lf 123155503644696) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042054213) (lf 1116987273641803820) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288167125515646877738) (lf 127557845344360) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3514795) (lf 1044953873557291070) (lf 3514795) (lf 3514795))) (node (node (lf 15235113123) (lf 774704901438930972) (lf 15235113123) (lf 15235113123)) (node (lf 5167996941) (lf 1116994970222805046) (lf 5167996941) (lf 5167996941)) (node (lf 7986798647) (lf 8560199054298754662412) (lf 7986798647) (lf 7986798647)) (lf 864776894657298443))) (node (node (node (lf 1663115) (lf 136348770959412) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 109964048269376) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066907) (lf 109956934828104) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 7231862351899992031258) (lf 3195157) (lf 3195157))) (node (node (lf 46732801122323) (lf 7114227723) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685107357) (lf 1026915279751774252) (lf 12685107357) (lf 12685107357)) (node (lf 9003074085041039229124) (lf 1117018059967381604) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440961) (lf 1044936279760633894) (lf 3440961) (lf 3440961))) (node (node (lf 103914386186381) (lf 1026904284635496472) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412634141899923931268) (lf 918839882200645684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 972858892767887372) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 10846928735012479320070) (lf 1116978477548355612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 647239) (lf 981896874993221686) (lf 647239) (lf 647239)) (node (lf 1007723) (lf 747678904554356756) (lf 1007723) (lf 1007723)) (lf 11543085067)))) (node (node (node (node (lf 1204357) (lf 1138794) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 11543412780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 630857) (lf 1117015860944044086) (lf 630857) (lf 630857)) (node (lf 17248805055) (lf 891813891221798932) (lf 17248805055) (lf 17248805055))) (node (node (lf 7527046286980775231620) (lf 102260219002891) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 13690912844) (lf 1466419) (lf 1466419)) (node (lf 12913153249393488019486) (lf 1117004865827684428) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490077) (lf 909818389160312864) (lf 3490077) (lf 3490077))) (node (node (lf 84023517546408279781031942) (lf 1117015860944044039) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047604256) (lf 900814489111822380) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266394278) (lf 134702523793446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260753) (lf 972885283463266352) (lf 3260753) (lf 3260753))) (node (node (lf 12819095707) (lf 8412634115505134338072) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 1008918473160097844) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007699) (lf 909804095509102604) (lf 1007699) (lf 1007699)) (lf 3441021))) (node (node (node (lf 4630814725) (lf 1008900883859898412) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 15033172020) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 9150485886046581620800) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 1044917583901622294) (lf 3162371) (lf 3162371))) (node (node (lf 1695919) (lf 109960491614280) (lf 1695919) (lf 1695919)) (node (lf 34638307680279) (lf 15301640278) (lf 34638307680279) (lf 34638307680279)) (node (lf 140752589668568) (lf 1026940568519524436) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326251) (lf 7231889378995314442276) (lf 3326251) (lf 3326251))) (node (node (lf 14564139161) (lf 702645111867277336) (lf 14564139161) (lf 14564139161)) (node (lf 15235326147) (lf 981879282807259180) (lf 15235326147) (lf 15235326147)) (node (lf 1117020816129425608) (lf 134706147819630) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473755) (lf 1044943977549987910) (lf 3473755) (lf 3473755))) (node (node (lf 1335331) (lf 105563585773596) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 119853881704500) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108019663920054450) (lf 909828289194442764) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 83572212547608))) (node (node (node (lf 109961364504708) (lf 9328820276) (lf 109961364504708) (lf 109961364504708)) (node (lf 3288719399) (lf 16643981366) (lf 3288719399) (lf 3288719399)) (node (lf 123159866572952) (lf 981890278997311552) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195149) (lf 972886381230080022) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 112157300195339) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 15435907174) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139264581) (lf 125351439925334) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359035) (lf 1044953871812460580) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539944263818) (lf 136349643374616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926090784102505085681668) (lf 5637586996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742797) (lf 5534689831825006821388) (lf 7315742797) (lf 7315742797)) (node (lf 3424613) (lf 8191264204709729747014) (lf 3424613) (lf 3424613))) (node (node (lf 55528894275619) (lf 774704903586414620) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713566560397) (lf 1008911876090232886) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023655) (lf 675621310113693716) (lf 2023655) (lf 2023655)) (lf 85767544340491))) (node (node (node (lf 42334217805837) (lf 105562444922934) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (node (lf 999920078253867162) (lf 981894675970048072) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 7453232287984164061210) (lf 3211543) (lf 3211543))) (node (node (lf 46732801187861) (lf 119852807929867) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 864785690750533676) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 101165002874900) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 8560199068592405823526) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873428) (lf 83568521297944) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 1008911876090232884) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 5682272791614206427148) (lf 16040911055) (lf 16040911055)) (lf 3424627)) (node (node (lf 11678310562) (lf 864776896133988380) (lf 11678310562) (lf 11678310562)) (node (lf 6375989323) (lf 5772050486) (lf 6375989323) (lf 6375989323)) (node (lf 208915397509228) (lf 882786895388737556) (lf 208915397509228) (lf 208915397509228)) (lf 1138742)))) (node (node (node (node (lf 1335435) (lf 94567328546860) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 125355869110316) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396644405983100600336) (lf 918836585679126586) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16040845503) (lf 1071957876316946452) (lf 16040845503) (lf 16040845503))) (node (node (lf 253963) (lf 1026922976333217803) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 126457528238156) (lf 3959873587) (lf 3959873587)) (node (lf 14967070927) (lf 1008918473831350348) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 111063023042592) (lf 3244321) (lf 3244321))) (node (node (lf 10604445847) (lf 1117018059967332363) (lf 10604445847) (lf 10604445847)) (node (lf 869299194305118384) (lf 9150485875051465343020) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274597) (lf 1103509463463952426) (lf 7047274597) (lf 7047274597)) (node (lf 3424597) (lf 8560181059691454447664) (lf 3424597) (lf 3424597))) (node (node (lf 14966841503) (lf 1026904284635758616) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147973) (lf 119852807913524) (lf 128106595147973) (lf 128106595147973)) (node (lf 679987) (lf 7453223273088327909388) (lf 679987) (lf 679987)) (lf 3383707))) (node (node (node (lf 1613957) (lf 1116987274916986924) (lf 1613957) (lf 1613957)) (node (lf 130303739125901) (lf 16643981364) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531287650685190164) (lf 105558888316992) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3227907) (lf 7453232285785140805654) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 1035937874786959432) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730988573316399126) (lf 123159932829786) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7181475939) (lf 123152416637012) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 7231916400593078714404) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 10200989720) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1116987273641639980) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 1044939575409836094) (lf 136355080093896) (lf 136355080093896)) (node (lf 3244383) (lf 127557845844072) (lf 3244383) (lf 3244383))) (node (node (lf 11208532131) (lf 10469687324) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 1035953265466703924) (lf 120410416455883) (lf 120410416455883)) (node (lf 958517) (lf 7453367388276404027404) (lf 958517) (lf 958517)) (lf 83572212711448))) (node (node (node (lf 1138699) (lf 119852807651339) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 12482936890) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 8486529200181396406336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 747682203089240090) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 5772050443) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 837764092583641132) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 1008926170412744794) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 828759099599880230) (lf 3506491) (lf 3506491))) (node (node (lf 18143888236557) (lf 774702704563159064) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 125351036895284) (lf 125907571876035) (lf 125907571876035)) (node (lf 892973) (lf 6124985642184786214924) (lf 892973) (lf 892973)) (node (lf 3408231) (lf 1044953874362597450) (lf 3408231) (lf 3408231))) (node (node (lf 125905692565667) (lf 85765531271196) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472097464516) (lf 918844280247222326) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 206716307161204) (lf 6125012668180596998164) (lf 206716307161204) (lf 206716307161204)) (lf 981870486713761803))) (node (node (node (lf 81000834017453136398098442) (lf 112155286749195) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416622125) (lf 12885770304) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853197) (lf 8486511190180933402696) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 7305676349792728727578) (lf 3326231) (lf 3326231))) (node (node (lf 86321931657363) (lf 125351037157387) (lf 86321931657363) (lf 86321931657363)) (node (lf 11732417495893935505438) (lf 981879282806997036) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029942616103) (lf 1103509462121775126) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342661) (lf 8560081977201117233194) (lf 3342661) (lf 3342661))) (node (node (lf 1302559) (lf 83569997692952) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 1116998268757737524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944113) (lf 6272586616372495335436) (lf 7449944113) (lf 7449944113)) (lf 3375481)) (node (node (lf 126455515504802) (lf 1026906483659014172) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449862223) (lf 7114227766) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 6272631656766815633428) (lf 2105533) (lf 2105533)) (lf 13422911560))))) (node (node (node (node (node (lf 286725) (lf 1138774) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 1116978477548781596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 126450683002934) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 828753600833699860) (lf 1941693) (lf 1941693))) (node (node (lf 95118293049477) (lf 119852807667723) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 119860189937736) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 9150620998433449492552) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 909828290133966874) (lf 3195163) (lf 3195163))) (node (node (lf 83572884127876) (lf 1026940568519524363) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819325103) (lf 864785692092792876) (lf 12819325103) (lf 12819325103)) (node (lf 135805726957799) (lf 16443441184) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 972888581595545642) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 7527172385566955733016) (lf 2080595991) (lf 2080595991)) (node (lf 113263121064130) (lf 1008916274136809524) (lf 113263121064130) (lf 113263121064130)) (node (lf 958563) (lf 7453178237092054122508) (lf 958563) (lf 958563)) (lf 3506553))) (node (node (node (lf 873787397950750852) (lf 94563637493771) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 59926403964965) (lf 12482723892) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107619411) (lf 981886980462428218) (lf 6107619411) (lf 6107619411)) (node (lf 135255903944894) (lf 693636808134836246) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1433745) (lf 918839882200645643) (lf 1433745) (lf 1433745)) (node (lf 102266595197074) (lf 15033172052) (lf 102266595197074) (lf 102266595197074)) (node (lf 193520556818464) (lf 9150621000632472748108) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260711) (lf 118760812396576) (lf 3260711) (lf 3260711))) (node (node (lf 153933305790484) (lf 136348770959466) (lf 153933305790484) (lf 153933305790484)) (node (lf 4765294659) (lf 9150503889449974857772) (lf 4765294659) (lf 4765294659)) (node (lf 8121032805) (lf 118759067967536) (lf 8121032805) (lf 8121032805)) (node (lf 3408215) (lf 1071975470382039088) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293657) (lf 981868288764755992) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107668906181) (lf 119852807929908) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219)) (lf 774702708119928856))) (node (node (node (lf 13221666949) (lf 105557411659787) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 688182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856248672278) (lf 1116998268757901376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326211) (lf 972874286601994262) (lf 3326211) (lf 3326211))) (node (node (lf 1187981) (lf 112159514853452) (lf 1187981) (lf 1187981)) (node (lf 136352328261784) (lf 125359358771296) (lf 136352328261784) (lf 136352328261784)) (node (lf 15504023779) (lf 136347495776340) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7453340379872779288612) (lf 3424565) (lf 3424565))) (node (node (lf 102814874558611) (lf 10201235480) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021443) (lf 9150593961442522431532) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176133265261609034) (lf 1103509465611436106) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408225) (lf 972888582937722942) (lf 3408225) (lf 3408225))) (node (node (lf 12013854883) (lf 10469851164) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 864793387331960886) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147479) (lf 8560181039900245147660) (lf 8121147479) (lf 8121147479)) (lf 85765396856843))) (node (node (node (lf 1155211) (lf 9329000500) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (node (lf 122610379350219) (lf 8486421118188385828936) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 891797393312579610) (lf 3293455) (lf 3293455))) (node (node (lf 12013756563) (lf 123154631229524) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 94563771777068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108474425509) (lf 1035951066711900256) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 864774695634239512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311429) (lf 102261695397940) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909)) (lf 3285391)) (node (node (lf 125355399856260) (lf 85767544553500) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097415308) (lf 109958276907062) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9445854497302812360920) (lf 7305604288900155785236) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 85771235967004)))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 105564659515436) (lf 102816082665643) (lf 102816082665643)) (node (lf 647245) (lf 119853881704502) (lf 647245) (lf 647245)) (node (lf 17249001695) (lf 7453250299084138692628) (lf 17249001695) (lf 17249001695))) (node (node (lf 6346382602072256233604) (lf 136348770959414) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 13422641224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909938767) (lf 112157300260940) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 972888580521803802) (lf 3375389) (lf 3375389))) (node (node (lf 47832446984211) (lf 1026943867054456843) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356162593) (lf 864785693569187884) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608413863) (lf 118758262661156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 7453340386469849055280) (lf 3178833) (lf 3178833))) (node (node (lf 6375596055) (lf 8412616101106624823320) (lf 6375596055) (lf 6375596055)) (node (lf 126457663250626) (lf 112155823800372) (lf 126457663250626) (lf 126457663250626)) (node (lf 974931) (lf 855760899175350284) (lf 974931) (lf 974931)) (lf 3375485))) (node (node (node (lf 4630618117) (lf 981879282806915083) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 688180) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569923) (lf 7527172407557188288576) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 101165136347158) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695883) (lf 1026926274868150283) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 16643981396) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709958095064) (lf 7114244180) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331))) (node (node (lf 12416393365) (lf 7526974227183351070744) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 1035922479140995116) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659657) (lf 14497022075) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359067) (lf 1044942878038360132) (lf 3359067) (lf 3359067))) (node (node (lf 87046201075363972919820304) (lf 10469408796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1044953874296258756) (lf 136347495612468) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1859795) (lf 7453277316283856453644) (lf 1859795) (lf 1859795)) (lf 918817891967762443))) (node (node (node (lf 581639) (lf 112155286732811) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 15301640246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136904298930329) (lf 1116998268757917760) (lf 136904298930329) (lf 136904298930329)) (node (lf 3514795) (lf 7305793441184017317910) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 981896878281670732) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 126459138850916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007331) (lf 1117012562409111638) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 972886382169604132) (lf 3359031) (lf 3359031))) (node (node (lf 120409073901723) (lf 125354526933016) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 105557411676212) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 134706148081774) (lf 1941613) (lf 1941613)) (node (lf 3539297) (lf 972886384317087812) (lf 3539297) (lf 3539297))) (node (node (lf 8338730055520019054755) (lf 6862963500321660567580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 918839882200645686) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 8781559983183671934988) (lf 7986667575) (lf 7986667575)) (lf 900805696709787676))) (node (node (node (lf 1155085) (lf 102258474139659) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 112163071557696) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 981894675970031688) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 7453223280784909303834) (lf 3227925) (lf 3227925))) (node (node (lf 29139004497941) (lf 9329000532) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559213) (lf 1035922479140732972) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041039229092) (lf 1103472078054785036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473729) (lf 1071957877524906022) (lf 3473729) (lf 3473729))) (node (node (lf 121506572230797) (lf 1116976278525083672) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 105558753935412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960551) (lf 8191020978444014092300) (lf 7449960551) (lf 7449960551)) (lf 3482023)) (node (node (lf 10847144907794593103878) (lf 837755298369716252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 778319) (lf 1008918473160097846) (lf 778319) (lf 778319)) (node (lf 1007707) (lf 765693303332274196) (lf 1007707) (lf 1007707)) (lf 11543863340)))) (node (node (node (node (lf 1335429) (lf 16643981323) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 11543429164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 794701) (lf 125351439925302) (lf 794701) (lf 794701)) (node (lf 16577847519) (lf 909828289731313684) (lf 16577847519) (lf 16577847519))) (node (node (lf 139275) (lf 102263910203450) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 119860458373196) (lf 3691421747) (lf 3691421747)) (node (lf 15101321435) (lf 8412697194487219961932) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 118758396182560) (lf 3522845) (lf 3522845))) (node (node (lf 86871620378770) (lf 1117015860944044043) (lf 86871620378770) (lf 86871620378770)) (node (lf 175926222913568) (lf 900814489246040108) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076843046387410583718) (lf 101166210834470) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 8560172052492199690288) (lf 3342673) (lf 3342673))) (node (node (lf 14966579355) (lf 918817893981454360) (lf 14966579355) (lf 14966579355)) (node (lf 7047028807) (lf 112157300195380) (lf 7047028807) (lf 7047028807)) (node (lf 1007667) (lf 118756651302924) (lf 1007667) (lf 1007667)) (lf 3473789))) (node (node (node (lf 1155205) (lf 1026915279751708683) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 15301640244) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531287650685304900) (lf 918839882871832640) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3187075) (lf 7453223278585886048278) (lf 3187075) (lf 3187075))) (node (node (lf 927837191354318986) (lf 981894675969933323) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 34638307581975) (lf 15435874390) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589652184) (lf 119853881704532) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440941) (lf 7453250307880231714852) (lf 3440941) (lf 3440941))) (node (node (lf 972878684850667668) (lf 9150287705672744402968) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 13624729795) (lf 1008900880974135340) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093924) (lf 1103492972131467326) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490139) (lf 118760813297738) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 109961632350236) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 1117012562409111604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 1044936278015803404) (lf 991349) (lf 991349)) (lf 981868287690473483))) (node (node (node (lf 13422952580) (lf 5771788299) (lf 13422952580) (lf 13422952580)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007576) (lf 9150566950839874437184) (lf 136354476007576) (lf 136354476007576)) (node (lf 3244301) (lf 8560181045397803286550) (lf 3244301) (lf 3244301))) (node (node (lf 5570224147) (lf 112159515033676) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276715) (lf 136354877866086) (lf 105015911276715) (lf 105015911276715)) (node (lf 59930162520133) (lf 1117018059967332438) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391803) (lf 828755801064947750) (lf 3391803) (lf 3391803))) (node (node (lf 8043618172539877081226) (lf 774702702281457688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681079912863791333380) (lf 5771804724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742765) (lf 5682263784414951669772) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 8781560015069509140550) (lf 3457381) (lf 3457381))) (node (node (lf 29140078338053) (lf 8486276978811053899804) (lf 29140078338053) (lf 29140078338053)) (node (lf 121509793849485) (lf 1026926274868150326) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 6272568606372032331796) (lf 2039929) (lf 2039929)) (lf 85771235786780))) (node (node (node (lf 80999653353768227677749252) (lf 109955995058183) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253801626) (lf 8412697192288196706376) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 6494019610548032061466) (lf 3227927) (lf 3227927))) (node (node (lf 46732801122309) (lf 119856096297046) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356244535) (lf 900814488306368556) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 134704671129620) (lf 1892455) (lf 1892455)) (node (lf 3457347) (lf 1044953871946678310) (lf 3457347) (lf 3457347))) (node (node (lf 990895282651873420) (lf 83568655515672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56630687899719) (lf 1026926274868150324) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911023) (lf 7453160222693544607756) (lf 16040911023) (lf 16040911023)) (lf 3473779)) (node (node (lf 126455515504802) (lf 7527172387765978988572) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449731147) (lf 119852807913526) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 891794094777696276) (lf 2105589) (lf 2105589)) (lf 12483387450)))) (node (node (node (node (lf 1597579) (lf 94567328563244) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 126455380754476) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 102261695610938) (lf 1728595) (lf 1728595)) (node (lf 140753999085790) (lf 7453340371076686266388) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 647179) (lf 102263910383674) (lf 647179) (lf 647179)) (node (lf 3691405347) (lf 13691076684) (lf 3691405347) (lf 3691405347)) (node (lf 14967070879) (lf 9150593979034708475980) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 127555697704992) (lf 3277089) (lf 3277089))) (node (node (lf 10604437650) (lf 1117018061242564708) (lf 10604437650) (lf 10604437650)) (node (lf 1153027620231151800) (lf 918828887621337132) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500755045) (lf 101166881873968) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 972888581998198832) (lf 3473749) (lf 3473749))) (node (node (lf 53330676293663) (lf 83569997938712) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512069) (lf 123151745450036) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 972867688861040652) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 702645106632753163))) (node (node (node (lf 10000375941) (lf 3624304651) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 12482723894) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 981890277923520576) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 972868789043773462) (lf 3252619) (lf 3252619))) (node (node (lf 139277) (lf 1117002666804314119) (lf 139277) (lf 139277)) (node (lf 136902151184537) (lf 125358956118106) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181492323) (lf 1117015860944044116) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7453277329477995986980) (lf 3211569) (lf 3211569))) (node (node (lf 85232590831888008332066826) (lf 102264782405656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 8265123224305089069100) (lf 15235375299) (lf 15235375299)) (node (lf 136355080077512) (lf 134704671522884) (lf 136355080077512) (lf 136355080077512)) (node (lf 3277151) (lf 1044957171689521246) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 119857237147676) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 125351439925300) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 972885281047347212) (lf 2040053) (lf 2040053)) (lf 10469212171))) (node (node (node (lf 106507) (lf 119856096297012) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 12482953274) (lf 7449468971) (lf 7449468971)) (node (lf 12765696389844703002698) (lf 1026926275271098432) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 765696601867157530) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 9328836692) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221098) (lf 864785690750517292) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678076773038304280644) (lf 9150593986731289870426) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 7453277330577507614758) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 8043555118842196099096) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 7113982004) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693645) (lf 6272559594774731063308) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 1071975472126869578) (lf 3359083) (lf 3359083))) (node (node (lf 125905692565637) (lf 918820090991247388) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 109956800512054) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307144808) (lf 6272586620770541846548) (lf 206716307144808) (lf 206716307144808)) (lf 1008892084880637963))) (node (node (node (lf 86321394720901) (lf 5637586955) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477615) (lf 136352327729216) (lf 4362477615) (lf 4362477615)) (node (lf 14832853149) (lf 9150593976835685220424) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 7453250302382673575962) (lf 3408153) (lf 3408153))) (node (node (lf 86321931657349) (lf 9329000534) (lf 86321931657349) (lf 86321931657349)) (node (lf 11732417495893667069982) (lf 1008900880973873196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 57731273252903) (lf 765696606900404250) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 909828291207708714) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 7527136356769936703512) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 918844280247222324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909361) (lf 828747003226963980) (lf 909361) (lf 909361)) (lf 3408249)) (node (node (lf 1400875) (lf 85769021194268) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 136347495596086) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 6493992585651732906004) (lf 2007277) (lf 2007277)) (lf 13690830859))))) (node (node (node (node (node (lf 155659) (lf 14630871130) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 11543150636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 7114244150) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 7453232284685629177876) (lf 1810621) (lf 1810621))) (node (node (lf 112710479093893) (lf 123151745204235) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 123158724870216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 1117002666804592712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 999900282681540634) (lf 3244315) (lf 3244315))) (node (node (lf 85771907383428) (lf 119853881704459) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819325087) (lf 864785692227010604) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 134705744511008) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 1044953872215113770) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 900803493995544600) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177416278210) (lf 1026930672914726964) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 958547) (lf 972862191302819852) (lf 958547) (lf 958547)) (lf 3539321))) (node (node (node (lf 1089541) (lf 94567328809004) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 12885426228) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151123) (lf 1008908578226700346) (lf 5839151123) (lf 5839151123)) (node (lf 2105593) (lf 828747003898052630) (lf 2105593) (lf 2105593))) (node (node (lf 1695889) (lf 105558753935371) (lf 1695889) (lf 1695889)) (node (lf 29140480991253) (lf 15301640276) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025212121) (lf 1117004865827848268) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 999910174259494944) (lf 3309863) (lf 3309863))) (node (node (lf 10268893333) (lf 85772107743256) (lf 10268893333) (lf 10268893333)) (node (lf 5033730115) (lf 94563772039212) (lf 5033730115) (lf 5033730115)) (node (lf 7047258185) (lf 1103509463866605616) (lf 7047258185) (lf 7047258185)) (node (lf 3424599) (lf 909831590682116158) (lf 3424599) (lf 3424599))) (node (node (lf 87045020344130017658339344) (lf 1026904285038542872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14564270277) (lf 123151745466420) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651)) (lf 83572212269080))) (node (node (node (lf 13221798021) (lf 105562444922932) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 704566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419007622332438) (lf 981890277923536960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3350935) (lf 909828289865531414) (lf 3350935) (lf 3350935))) (node (node (lf 11879456909) (lf 112155958018059) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 1008926169741606998) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 7305793448880598712356) (lf 3473717) (lf 3473717))) (node (node (lf 120407060603027) (lf 10201251864) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 1026915280154820652) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261609002) (lf 134705074339934) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440993) (lf 8560199081786545356862) (lf 3440993) (lf 3440993))) (node (node (lf 15235080355) (lf 136349911810076) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 102260353220662) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 972888579582279692) (lf 8121147447) (lf 8121147447)) (lf 85771235524636))) (node (node (node (lf 1269899) (lf 136347495333895) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 12483117114) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350171) (lf 918844282260521032) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 909811792090497050) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 125351037141003) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 981879282806980652) (lf 12953559227) (lf 12953559227)) (node (lf 125909316706469) (lf 1117015860944126048) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 118759605190694) (lf 3375425) (lf 3375425))) (node (node (lf 1279039888305586188) (lf 918817891967991832) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026932878649893058) (lf 1116994970222805044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906480301) (lf 7305577262904345001996) (lf 15906480301) (lf 15906480301)) (lf 3375473)) (node (node (lf 125355869642884) (lf 981870486713974812) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 1117002666804314166) (lf 1695823) (lf 1695823)) (node (lf 9445854497302812360888) (lf 7453178241490100633620) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1116978477548142603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436177510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 109962706092076) (lf 102815948431523) (lf 102815948431523)) (node (lf 794703) (lf 1117012562409111606) (lf 794703) (lf 794703)) (node (lf 17249001663) (lf 7453277320681902964756) (lf 17249001663) (lf 17249001663))) (node (node (lf 7526974222789667537028) (lf 900822184887795723) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 136352864600136) (lf 105564995960976) (lf 105564995960976)) (node (lf 105784551419033653416149022) (lf 1117004865827668044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 882795691481792544) (lf 3440925) (lf 3440925))) (node (node (lf 84022336846697872777953286) (lf 123152416636939) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 9150449846254446313516) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 1103509463061299236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 7305793455477668479024) (lf 3211601) (lf 3211601))) (node (node (lf 6375858207) (lf 918817892505059352) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 112155958018100) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 882782497342226444) (lf 974899) (lf 974899)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 981879286095626284) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 704564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 900825484228100160) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 909809593067241494) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433759) (lf 105560230330379) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 14630469718) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1153045214564942040) (lf 136347495612500) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260715) (lf 7453232293481722200100) (lf 3260715) (lf 3260715))) (node (node (lf 14563877013) (lf 702645110390882328) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 94565114216492) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 134705074077790) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 909835988728627270) (lf 3391835) (lf 3391835))) (node (node (lf 87046201075363972919787536) (lf 10469425180) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 1008926169741606964) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 8560081960708442816524) (lf 1859763) (lf 1859763)) (lf 83568521052171))) (node (node (node (lf 13490135185) (lf 112159514787892) (lf 13490135185) (lf 13490135185)) (node (lf 1433647) (lf 15435874358) (lf 1433647) (lf 1433647)) (node (lf 136903761928345) (lf 8265123235300205346880) (lf 136903761928345) (lf 136903761928345)) (node (lf 3547567) (lf 972885281718435862) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 1026932871938015243) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 15301689444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1035953273856082082) (lf 123152416637014) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408183) (lf 8560181053094384680996) (lf 3408183) (lf 3408183))) (node (node (lf 6862900449933387776138) (lf 126454038577176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412128261) (lf 109955995058228) (lf 46734412128261) (lf 46734412128261)) (node (lf 893035) (lf 1103509466953613406) (lf 893035) (lf 893035)) (node (lf 3375461) (lf 972888583340376132) (lf 3375461) (lf 3375461))) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 105558753935414) (lf 5167947789) (lf 5167947789)) (node (lf 2040055) (lf 1044953870201847820) (lf 2040055) (lf 2040055)) (lf 918820090991050763))) (node (node (node (lf 42333143965709) (lf 102263909990454) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226795) (lf 12885590080) (lf 12819226795) (lf 12819226795)) (node (lf 120410684874907) (lf 109958277005384) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 6272640667264605274138) (lf 3277077) (lf 3277077))) (node (node (lf 46731190542357) (lf 136347495596043) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559197) (lf 94565113954348) (lf 12953559197) (lf 12953559197)) (node (lf 9003056068993060733092) (lf 1103472078591655956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506497) (lf 7453340380972290916390) (lf 3506497) (lf 3506497))) (node (node (lf 846763051944411276) (lf 864774695634255896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878448541828) (lf 105558888153140) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960495) (lf 8559955859918876213260) (lf 7449960495) (lf 7449960495)) (lf 3359091)) (node (node (lf 88859811120685952352403462) (lf 837755299711893532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 909391) (lf 112157300195382) (lf 909391) (lf 909391)) (node (lf 1007675) (lf 101165002129428) (lf 1007675) (lf 1007675)) (lf 425995)))) (node (node (node (node (lf 1597573) (lf 16644137080) (lf 1597573) (lf 1597573)) (node (lf 837765199746654346) (lf 119858310889516) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 794697) (lf 1117018059967332406) (lf 794697) (lf 794697)) (node (lf 16577847487) (lf 999900282278887444) (lf 16577847487) (lf 16577847487))) (node (node (lf 253969) (lf 102260353220619) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 15101321423) (lf 981896876067078220) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 909820588183601184) (lf 3178785) (lf 3178785))) (node (node (lf 86871620378770) (lf 1117015862219309152) (lf 86871620378770) (lf 86871620378770)) (node (lf 106115691389105) (lf 8043681230626878980140) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 134704671277094) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 7453376415266868084784) (lf 3375445) (lf 3375445))) (node (node (lf 12819095703) (lf 83568655761432) (lf 12819095703) (lf 12819095703)) (node (lf 7047028805) (lf 1117004865827602484) (lf 7047028805) (lf 7047028805)) (node (lf 811091) (lf 828752500785184780) (lf 811091) (lf 811091)) (lf 3506557))) (node (node (node (lf 1220741) (lf 94567328989228) (lf 1220741) (lf 1220741)) (node (lf 130304007577771) (lf 15435874356) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531287650685304852) (lf 918839884214009920) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195139) (lf 972867689532129302) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 1026930672914726919) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 868438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 1117012562409111636) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 8560054952304818077732) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 94568200896536) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1026915279752052780) (lf 14161600707) (lf 14161600707)) (node (lf 128108541542600) (lf 134704671473726) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539291) (lf 999910180299456586) (lf 3539291) (lf 3539291))) (node (node (lf 2885984291) (lf 112160655638556) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 123152416636980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 7453340366678639755276) (lf 958565) (lf 958565)) (lf 981868290979348504))) (node (node (node (lf 13423018116) (lf 9328836660) (lf 13423018116) (lf 13423018116)) (node (lf 7449485359) (lf 109963645616186) (lf 7449485359) (lf 7449485359)) (node (lf 136354006106264) (lf 1008911876761583680) (lf 136354006106264) (lf 136354006106264)) (node (lf 3260685) (lf 1044953870872936470) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 1117004865827602439) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 16643981418) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930162520101) (lf 126450951569494) (lf 59930162520101) (lf 59930162520101)) (node (lf 3440955) (lf 7453250308979743342630) (lf 3440955) (lf 3440955))) (node (node (lf 1286173) (lf 7527046284777389129752) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 119852807667764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893029) (lf 666609712812425228) (lf 893029) (lf 893029)) (node (lf 3506533) (lf 1044953874094161990) (lf 3506533) (lf 3506533))) (node (node (lf 55528894341157) (lf 774704904928591900) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871693) (lf 105560230330422) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583272) (lf 7453160227091591118868) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 85767678558219))) (node (node (node (lf 81000833945388945089052676) (lf 109955995058187) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (node (lf 990912328639266970) (lf 981894677043822664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 828755800259641370) (lf 3277079) (lf 3277079))) (node (node (lf 83417800140907063963435012) (lf 123151745466379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738356244527) (lf 918828887084285996) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273482279) (lf 134702523662358) (lf 57731273482279) (lf 57731273482279)) (node (lf 3178821) (lf 828759099868315690) (lf 3178821) (lf 3178821))) (node (node (lf 8117414155484147122316) (lf 981868287690719256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630151012419) (lf 1035933474257109044) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407076245678) (lf 972859992279531532) (lf 131407076245678) (lf 131407076245678)) (lf 3506547)) (node (node (lf 15436406946) (lf 918820091528314908) (lf 15436406946) (lf 15436406946)) (node (lf 6375989319) (lf 123151745450038) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 909808493555613716) (lf 2105581) (lf 2105581)) (lf 12885426187)))) (node (node (node (node (lf 1335443) (lf 837764092583575563) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 11543593004) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 102261695627322) (lf 5839167571) (lf 5839167571)) (node (lf 140753999085758) (lf 7453367392674450538516) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405331) (lf 136353133035596) (lf 3691405331) (lf 3691405331)) (node (lf 1008928926708908190) (lf 1026932872340865100) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 909831583300042784) (lf 3326241) (lf 3326241))) (node (node (lf 1253401) (lf 1117019159478976519) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151792) (lf 8265060173910305767468) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731273498697) (lf 134702523875376) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 8191264192615101841456) (lf 3490133) (lf 3490133))) (node (node (lf 35736342732825) (lf 1116976278525345816) (lf 35736342732825) (lf 35736342732825)) (node (lf 128107668906183) (lf 125351037141044) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023669) (lf 8560027917512914272268) (lf 2023669) (lf 2023669)) (lf 702645114081869848))) (node (node (node (lf 11074117765) (lf 9328574516) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 12885426230) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 1008911876090396736) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 828755799991205910) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 1117002666804314123) (lf 3288604689) (lf 3288604689)) (node (lf 12886417560) (lf 126458467762266) (lf 12886417560) (lf 12886417560)) (node (lf 6913024067) (lf 1035953265466703956) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 8560081973902582349860) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897477251082) (lf 105563317338136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 981879283881033772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030211084363) (lf 1103509465208782916) (lf 61030211084363) (lf 61030211084363)) (node (lf 3318163) (lf 1071984267011932264) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 123155772080156) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1117018059967332404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 8560172032700990390284) (lf 2007269) (lf 2007269)) (lf 10470121500))) (node (node (node (lf 221195) (lf 123154631229492) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844703002650) (lf 1116998268758081600) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 101165404782618) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 119852807913483) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221082) (lf 900814488306352172) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678076773038304280612) (lf 1026940568922259546) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211583) (lf 855785095410728998) (lf 3211583) (lf 3211583))) (node (node (lf 18143888187405) (lf 8412490000317058220056) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 136347495350324) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 1071984269159415912) (lf 3391851) (lf 3391851))) (node (node (lf 94569074278532) (lf 1026906483658752028) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062962225558880396) (lf 981894675969933366) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956300009) (lf 828747003763834900) (lf 141303956300009) (lf 141303956300009)) (lf 1026906483658555403))) (node (node (node (lf 95118293082253) (lf 9328820278) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477613) (lf 112163608428616) (lf 4362477613) (lf 4362477613)) (node (lf 15101305037) (lf 8486529204579442917448) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 8191120065332397817882) (lf 3490073) (lf 3490073))) (node (node (lf 702645114753925252) (lf 136347495612427) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953575611) (lf 94565113970732) (lf 12953575611) (lf 12953575611)) (node (lf 56631493189671) (lf 909811794976522266) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 7453340383171314171946) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 864774696976515096) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 109956800512052) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892977) (lf 7010456379322219577356) (lf 892977) (lf 892977)) (lf 3424633)) (node (node (lf 58827831877675) (lf 1116978477548601372) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 119852807929910) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 828752501322055700) (lf 2007261) (lf 2007261)) (lf 13691347020))))))
set_option maxRecDepth 524288 in
private def p27817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x954164820b0d5a1aac3bc878b0cea1a8c34c9065017e425c7175065806a03148098187006a03148158e471c5e0c340d381590d4a375a815c18700960ad483546859ce61a1405f8e928d0b00d40629013030e3b5c16480c504aa1a140ab902b0d561e2c36f90b71d251a1671d80d3030e0b24030813b0d0a1e2c34c90991d25197683284a30cba1e2434b827f035d40ae0308065041608240db821d20563aba830c6ad0d561de43c586750cbe418408850b7861a0bea85ac0cf1bad42ce0ad8e929fff082c35687790d463ffa830c48d013d1b8e1058689a0c21a22190c73f0dc50c6e19085fb06351c2637287089f6b00e47da509b806e426a341c7890d05190600786410d4d043e0668121021d42c612590af818e0a3a856c1bb04ea07ca855c1bb03c940de81b820a9eef01a47bb50a980720152853c4a30359419606190648cc7198c04f50a5825240ca83cc04b20f1428e22584b4a1430e8c02a509f881202d284ec41f1ef1408e8118078a137049c028466f8eca19ba84cc30d034d425e15a8ffea12b0ec45425093843a0a02848c2591ffd1c1e3c58706a11f01a413280b4878701ac1e15019813e406408843c580d60f12846c2670169422e05380b3051527c618689f0a11317347bc5087814e0a3a842c21d0515420e05180af0515420617a81a6a0ff197404f5001a00207b23b8c7910ee2167283ec32d06d10be616482f88dc31d94370507b86160874143507981a6061403082c9056a04ec8358ffda0361a1a31bc00f013e3ff431b50778e7e1ac2804c069201141d60cc81168df31de437c5073837a0922381c6e50e0541c618b828ea047408c04f506f8cbe027a836c2c9200f027c803813aa0d7034c087420585920812834c425090e117a82fc0af20bd419e1348244a0cb0fb404f46d58f221b52831d01b0d3541863b286aea0bf028c147505d8e2a1b9432d505b8086041282cc6b10e7e196282bc267051d415603280c7047a40aa320c73f0c81414e11e828aa0a3099c0f945d98bb2413e2f9877d0f221e3a826c0a32039412e06b81188c9b193438f504984ce3fea823c747094941164f780f318391cbe3c8872e8eff1e043bf50438cca027a38cc7910e313ec62dd829705591aa63548fb105011a863508ffea0830a5c155503f88423de281ec0c50ccd40ee0cb8114a073081c81bc09f1ffa1aaa81ac7890d5140ce06280509f6700e47d950318ef21a8a817c049013e406408946d38f361b4a329c78b0ca53de62ce85f31ef21dba816c4df200b1674802874ea05700fc046502180c2012c0dc90210d43081c35090298f161aaa813c04b204140960be815b013e01dc811c65d0f121942333c065006a0232323c703013e191c33346618cc2027a37fc7790dfd40860dc81eca03f01d414086530f161af280ec03700a1405e80b809ea0371de433a50198cea1de433050178cc63e9c08750158f1219c231ac0490c69404e08f8050a02309cc0f9500f8eca1a22806c185021d402e29681e4a01306f410d46fd8f121bf2803c6851ffb1e2c32f463d8d2e06a231cc30b07ce069c04f8ffd0d2d054e03381528c6b034c04f865d0cbe198431a86390c7a1a5c3428675035204f424381108d4b04b402846778cee1d94352466b8f1619aa802c79b0edd079e03481e69f3b01ac7ce46438c861a9a801c03500a11d7e3c8875ea0031a9c04f86430cc9079e137821683c3078400a81e682ab019c0aa4fff837207aa0aac0df02a93ff63c4865c9ff706ec0f9476b8b06192e325876a9ff30cb41c44ff7802e008c0ef478d8f1a17ca7fac06702a91b4620184aa8c9f193c3684fe39fc61b4a0e3c1c5038e16ca7f9c2ef1f990aa607481cf0551193632687849fe306842524fef81020f927f6c13902c13fae3be86c38f221b0a7f4c5b9083e10da7f3c5c906ea110a7f2c1a506211b363cd86cc8d8b068c18846498d8a0c4432486ea9fc71e6c3604fe1855a3e862f98fa10d89176e2da85da9fbf042c15c47738ee616727eec68f0e371e0438d472d8e5a1e6c3464fdb8b9e187a33fc64d0cfd3f6638b8fd78f361cb27eac7170e471e6c3914fd385be0b8415082149fa31a3c7e7c7810d893f362418fc89f97072c13882149f9302040ba4fc78b9a3f1608584449f0716847c14fc385de18227e0c26d04291d1e3bf87810e8d3efe31385e69f7b16e420f84349f77004c0108368837f06fc0de82e29f730b7c1718069037a09bc10a4fb785fe0b7a7dac0c900a13ece1d580569f631e2435d4faf85d20b8a7d6c0a3014e127a7d5c62b1f530bb43044fa78eca19da7d2c0ad00493e8e2f987531f431e043c941c1837e07042d94f9f87fa0e127cec3ff07893e6e2f285d107193e6620380b49f2f03742184f9588fe0f827c9c021020d1ce63c487389f23035c0804f8f88fe0f927c6c5bd0b9e17a27c5c0c900a93e261d480548a67173c2e985329f0f17cc187878f0f221ba27c2c48305e218227c1c2ef1f03120c3044f7f8bda0ec42a98f7d88ba3dee2f9872d1ef31e6c3c64f7784e2085a7bac5ed0aa60ec42a44f738efa1d463c887509ee317cc35b876d0f293dbe23f86089edb17b41d884629ed7039c0a84f698b6a171c2ed4f678b6a176c2c782aa9ecb17bc14d82f5059907ee0e1826d03f53d8e2f68487084a11722ebc5b50bad3d8620984171939) (q (ReplayFast.packedGroup 6 0x189c7c6479582ba1e5269ac253017600ac11487888f3710841a384348f3340c43c547978bc614ea3cac0cf0ccd1976061865c8f2706348304635831218d2338c2510ce11e4600b8f928f13017480f478180ba408a3bcc04b20011dde05c90248ccf096c333420580c208123b9c5bd1f35043e0bf810e8edb0324801476584b240822a4c5eb0a91152e2f5854a8a8f17ac2a345458bd61512230c5ed08c111762f6845c89c316dc270413b80be04ea03cc05d00f1081e0308206827b017c09e437d809a0df203ac05d00e90ede03183b686f701341bd437f809a0dfa0f7c04b03dd07b602581ec822701240894111809204421dac063076901de02e807680f7017403d42af8b760aba156c5bb05590ac62dd82b0887716e421d44398b7210e221bc5b9086d0aae2dd82aa8417018410542cd8bde0b32231c5ed08c5117e2f6845e85a717bc16942d18bde0b42167c5ef059d17762da85dc886b16e421a420980c20822271c5b709c513762db84dc89bf16dc26f47638f021dca393c7810e4d1d4e3c087528e971e443bb463b8ef218ea336c7790cd91c163c4907e8c671e2431946f38f121c12378c6f30de11b7637986dc8d971bcc36546b98de61ae234ac6f30d291a0637986808e931d2c3a447358e961cd2394c74b0e511c7e3a5871e8e171d2c38546938e961a4a195c76d06551d763b687628eab1db43aa46458f3619123a0c79b0eb91b9637287408e2b1b9438a46fb8dca1bea39ec7650e791a763b2869c8be71e642f9478f8f2e17ca3bbc78f0be51dd63ca85f28edf1e4c2f9459d8eee167237ac7750b3919163b7859c86571bd4195400f8c8a003a31fc63f001d18ee31d800e8c6718cc007478b8096424239fc0d300924032371c5bb20811b7e2f690688d7b01a47e546b780d23f02358c5bd1f7d1aae0238f88877f01ac1df409380ca024a048c065012113b62df84ec878301ac1e0421b80d2086a109c069042508560348214842f01a410b421980d208622f2c5bd0bc9023e032808e811b019404644eb8b7e13aa279c5bf09e513be2df84ee89e316fc27845e78b7a179a2f4c5bd0bd11aa60338f6a82a3019c0a8414f80ce053a32fc3351f3d0de601c8f8a83d718a4304409f83d6027c7778f0d1d123bfc025825300be06e474f817d017e197c1bc46a18d36069a338c6a9040d197e20681291e4d103601a903282e3158c3044127843a077a08ac76d0d6d027e0f5809f1d063b7477c805f030e0b2412f81b904161ac439f868b02e236b42068e9902b6199c0678e0f024e0452206c05f0196035c09d815d1c1d05c617c8f08813f07ac12a840d013e39f402f8e97017e0c3432f8da702b61a843388efc82df05c4303816e8d43009c01c8eb50452407a338c1290ce1045682681148ce3012c6d38e971cfa02fc353465f85f23bf209fc5670489027e12a80610372027c09f8d851cce088410386ab0f161af432f413f8372095409f8db31d3602ec110815b0ce11a16342815b02b235a2342cd9302ba37da09fc25500c206e4164820b0d561e2c36f8187027e088485b8d92827f04a412a80610592082c355878b0d7a197c6c980bb0ce2057409f80371bed19c603082c904161ac439f86590cce000c03a465f84aa19c209fc1571b2605747c88df6813f027c17c8e84813f06e4030804b04aa061c164820b0d561ac43c5873f0cbe1a6434586850cce04fc06580cf05f2095470a8e9b024e02fc18681ad022a027c0cc84891e6d1a1606282f9213619d674d81591c2919c605f830d0501199e030818705921b8c09d440d84aa3b5c7398061030e0b2474980bf081a368c110815b04121ac439f86590d164192206cee505f300d485241eb83d63bbc7868e891dfe392c025825300be06140dc8e9f017e0be41bccdb70442056c10386ab0d621e2c39f865f0cb2027c03a8027005a00a47a08e1d1e4e04b402b839d07d63d0a17ccf271d123a7c069818500be0de401a80c5017e404c17c4379806a03140328d35043a087c33380911d8a120c8549033025a05cc30282ef0582077c0f084c90a620d7c27542f98372094c025820720421ab435584f50ef21e2c33a865f0222027c1bc83e71e860e2c1d185811e8d07ae0f58e831dba3be4721805f030e0b24069825f03720ad410586ad0d561ac43bc878b0e7e19d436f868b20560be409d819f1d3107ae12a86710d0a012c3508e7d1c82369c02f8187056a02ec0f58eb500723a5c186815b081a047c353cf050ccb017c02b83a707423c0478183cf005a0fac812440d830e40ac83181a683d702ec02581b5045200ac0f586a70e7e199432c809f081a01e2350c25500c206e43508e291aea061c16480bb0442082c358873f0cb21a2c717815b20cb01d4001813a9fff0c2c15f46a3857e3a6a350c2b50372018402582550d46361411086a08d470ad40dc8061009609541648ffe8d0b095476b8e731c76368c03081870592034c11082090d621cfc34590b3027519c606280350d0a1a8c73e8e41202619c235dc56707b519c60c380c504aa40ac33887890d2e1aec74b80bf061a069c0ab90930ccd1a8e3518e2920d6419405f8e66a0d700d40629012a0cb0ad40c581b9006a031412a8e67061a41ac3bc90651d0941ae03080c50d361ab40d3820702ae08743335065809619d408786a51bcd1a8e0dc80610096) (ReplayFast.packedGroup 6 0x3ed40968e46984f01b412c81b902b61a1474f82c904161ab480d902b213638ba38ac26b051508fe11f812703721c540938003184e3c9c3b68ed182663d12613c1b90cce41e40678c271d32426c70a4e9982521db2613cdd70dc2391a38acdb70cce41e40678d75213635a217dcf270372199c0678e14847f000c093823f04b206e417d8ed11b6d0bee17d828e8dc304b43b642fb837209640ab903d043a081c35786e11dba0c2c20682fb1d3e056470e812d1e4d0bee12c82c905f508fe093800304d609640dc804b1d323b74135815704b206e4030804b207a087411f820705c240a48378715184d3b760c3817d1d3d309e1f78f490592103c6134ed18d0a0b2484d820b1aea1ab475ed01b20551c56250826b207a00d410e824100aa023c103838f078e11fc35983db0e2a0e7420d83ef07d63d5274cc0611b6e3734164818707de40da345c40b03510b2e0cd8308824f39cc00182cb1d263b946d180b902b6032476b81271dde082618b8e98824f096c09386651c0e3abc0968fb4824f0574067825b0592061c3ca813b036606dc3458eaf20ee00e409382089d3309a414742cb80060b2c772465d83361972741cf6b034d390e192837a85973c343b6400380060b2c7844e23835201dc707c6530d310b2e00182cb1df91a9e201838c8cbb09dc7cc457188060e2a246c66d0ca90b2e0018e85091a047c77881b904a60b2c110820720ee02ec030804b000615c40be90132086009c0168f2907d63cbc1ce8056891b000c7428ef10372094c1658221040e41dc32c86af0d3a02ec030804b0ae205f40ad81a92086102c03d42cb80063a1400182cb1b651226201838485970b2c00180c5200604bc79a42cb818a000c32e409fa136391a001c09f0912000c77c8dad1dba09647418e9902b602e43328ebd00be012c01c82cb025a015c78e83a707423c4478b802d09190b2e6d68edd04b23a0c74c815b0172199475e803900be012c70780290596047c02b8f1d074e0e847888f17091b0f3c1f5877685973b7412c817d0372033c34482cb00be012c1798ed1202a1a0c382813d091a044472181970252046a246c48d1e3e186c1f78f208ccb088c7a340038912027c7788f5d0006094c73e8d85037219946f3822100c202fc0968f408ccb02fc0af80291e85190614b82cc800702fc129804b0006369c320811f0cca390481d80130d4d199608f81211c1a3c1401b86649b970f3c03b4641800619c44a840039c4619040018027023e372c0ad80bf1ffe3bca6e5cdc7023e06e40be805f017e094c7818d9b1f66015c6e583a11f7e3702320c11f0372094c80986411f2635d26ddc3a700ad190612981b9202604846b480371b8e034c08f805f00963c0c6cd8fb300ae372c1d383a11b7619046e04f03823e06e40be80bf04a63c0c185819f0d12014416380a501460c22711d00d203e06e4129804b0d0a05bc71180292001388e342817d00be02fc6b48221040e1abc814869d1c4641ba806d00d203f04b44a85013817e056c7a1500d837202fc129868502de3d0c800c9270266371a7a1c2211e853d7673385711d2d3d661b685631f293bc67398ef11dad3ce601181e49da319a434b80f7034e3aa615586c30dd20c3a746c6d30f191aae011836a89131aac01a80c5091219c40284489806a0314244805102663a32355c40d02663c72338c1331e0918f6382863c8cbb15c4778809f2006047c0dc80bf006a05f4025825100c23aa410e821f011a02440ab848302e618141ed86710ef213d4761865d0d563cdc79c8403073a4002338c04b0372047c754817d04a20f9c33886ab07da0fbc76883a71eb21a6c818902709ea400479c4f59817e09fc0d34ed19eb2186c7ae4671809606e43388ea9817e05f41288061040e40a48378e1502b202fc12882070d5e1a74711c40f035112260628488837f06fc0ef4489813e3bc42b88489007a1a92244c0c5081a047c0dc8251006a04cc2448207043a087c0468091090605cc3028ea91da1122605f817d0096094403086af2052403c34e906f07ce388c0ac80cf035204f425084590912403424f8f58a01b066c7ac466f8cde18fa344c13b0d12082a800c32d070d3f2e32286c09f8300e402847998f321ab279ccf3909fa3cba320c4fd064a19048134fbf89fa0fac3bc4671843e3b0a2b8c571017619c46c94ea589fa1a8e192837c8ce33a6c20681331d4915c677881b904a201842b88d930442081c3389077061619641238fbf0d45091e6c986851bee00a403a4243848e181412145718ae210347dfc12d1d3515c67788571013d3aa685481e11d4f0d7c1ed457183723efc062806504a210342b88ea720523aa410345718ae23aa613f8a7a8ae306e4025825100c21d94103857120ee3aa2753c04b00c205ec0cd906f07da3a9a754d043030a38bc0948e9a8ae30f9c2b880b504ee3aa27dfc035018a01841858671043a40f4048848305de05ca7c1c35f0ac63e0c2754f9f8f1619dc39f4f9b8e5216727c9c19702353e4603a8005040d3dae18583089e833ffc3384ef19d263d046d1815b1dca3c347784ef3844209440308789000a19c2778c2511d2602fc6d182211e8e3abc7788fb30b023bca7a3c02b036e3d0e03a9059040d3d062068ee51e1b04cc7784f0380c2087c0db8670866717cc378831086630ccc19885b29c97))) (q (q (ReplayFast.packedGroup 6 0x2d403382e29e6f0f2c1e48d649e6b16d4797d04f1ed13c9e13f8f869e43160c32587829e3f1c240074f1d857e17a278bc45b07693c4628781f49e1b10847bf4f098e921e3a782c06904de02d2781c0cd01a63552780c0e51fe93bfe02490189de7061409d8ffd02213bc6314861c9ddf0a1417685670106092276ec3f909f20df276bc19101be0472120c2410523031c0484289852202941444ed19f9e1baa762c483011605e2761ca3b0a4a28d275ec4b909bd3ad625c902c9d5f113424084ae821318bc30441038212004c0814e9f8aae1e3274dc2bd0bd13a663a9876086e316ec3ba436786ce005c1b84e9780820f4c749c32f06d13a2614a86cb05553a1638f878e9d0715443c54e738e321d4426e8597086939b62aa878d0e821522723c7750eba152a720c6d71f9e3ec271dce1d086d38d623e8e2f829211ca714c4c90049387638f87850bb5385602f80630d1210843988e0f8e3610da706c77d0bb5381e26484c70049380621b80e902f1375e17486089b9b09fc1164dc981e605926e0c75d0ee936de17983109b271b4c3464d75826205ca613c5f30b12176a3ccc78d052e1b4c1694795852e0b4a3c9c1bd04291e2e03180610d151db63bf87608dc3413c2ed46af84f20c7a356c61905bd1aa602f805d0346058a352c6df0e621dfc2ed468b8976152a344c42108c51a1600981de8ceb120c7f982ef016a01940ba467388f611da338c32d07320e12335c3c3078a0cbc7c746678086079232cc15f00e918e62df81e48c6b12040bc44bf9b9a14046e044b3806a023a256c06707cf125c05a43398ace0f8a19bc46b0d510cae2258259896617e4256420784d20a2a09ec0751c1e06a204cc0c900763e22001c003013204f41038ed6841300f408242079cfa3a5c77e811f1f6a3ad4064805f00960a1c3b68e0d00a201646d38121005e004c01d8f051c8240ec83a8f0107423bfc104825f079e1dda09ec13d0132047c001876d040d08fe22c849e84130fb41f58f5283733e6c223413d827a096404c800303720cac1f341b9823e032480e811f1f6a09640dc8339023e3ed4064876d0d0a08fc1048336884710340b743e7823e3ed47338de71cda04847148e851d3236140af8664867341ac3428db30cca3b0a19bcdb70cca3b1211fc667047e033c3328d6885f70ce419b85b28417018412d906c827b000c09e82871dc904f60018099023e3ed475781b7019239cc70380cf1d2604840ac8ee51c76199c2118eee8133026409e80031d2e02e46d383e71df9027e1988368813304f404c80c11ccd026609e8003013e0262103c0c1017a364a093c7630e62117204fc09f01823a6a04fc269016e41c204cc13d024e000c1058099040e18e4143809e840f02641058127027a000c3708f27013f02dc83c809e8133000c093813d04160a1c04c80b7184e055c84d82068417049c0dc813d0132000c1058635097e0bea31ac635019e199c31ccdb701723a7a31acdf7017235a225fce990eda04cc7a281b920f242d4333420b83721a1425f82c904161ab480d902b0c6a3a6433a4207837236cc81e821d040e1ab47938ebd1c8d18d671781591bad12fe70e81591d3d04f609e80031dfa39f41438e0d07ce369c0ae828702de27121f3c6710ed9091e1f68704847f366c3ca8e00827b049c001823f027a03241348247051d0cae74282878192190a123c3171d0904f60648269027a01b4123819708460cac84d816f050e05f474d428784b206e4030804b1d3612fc34b81a706160a1c10e82070fca40a405a83e720dd12fe81a863886570cac211c12920760dde0098050848f09640dc804b06ee091c19586650846066c7238ec306f23a6c79a825900c20e8479b8f2f07ee18d2211c04b037209641bb8247065619942118e470022006c13482590372034c34482c71d863a6c0ef821d040e1abc34e8e8288470ddc13482590372018402580b507ce41bc814820b058e12fa195c15b1d35091e036826900c20c5c32182870d0a087410386af205241dc34e906f0cb2091c345807a827b09640dc813d0656364c0be909b0d0a35a40678689058e36cc0cb8269062e0c22195c19704d209640dc80610096019474c80b507ce3a6c0be832b2086198c0ab90770d3a069c83d8206827b09640dc804b06ee108c6ba8db301a609a40308317050e087410386430d0a1a2409e82c705963722321c0370d49108e1bb82090846391c032826904b206e4030804b01a61a2416384bf03363cdc09e8639a10a081a25fc25900c2012c25f8e9a884710341048422897f02d431c830888473a6c0ac8f35025e385209ec6af201e034c3c9813c86ef05f40c28e2e86570184032903d016a08741f39038847f000c064812704b2000c11f8e891cce1e2c6c2832b1c520ddc3328e6d1f6a04a4742437782be426c6f3432b8f16361473381811a0233fc12c81b900c2012c15a87991bce00a40af810f019a19cc33c8fa70c7e194c33590290c86198c7c8807701f207bc1138343084612fc1bb832b0ee91e6615a878b1b0a1e647368fb5025a3a123ccc2590372088c3cc82068f173b4473382b51c6a012c08786790c861e2a768ce291d323a1271acde70dc23a1211fc127000608fc61382590cca38d47628fb51da23c9a71ac2590cca06e43ca90791c6a426c70a8e0102523ed271acdd71c6a) (ReplayFast.packedGroup 6 0x24842e9861f0ad6151c25d891d0ac620dc48b484b8a5a13aa41bc06b00ca0f7c1af8417118120ce2e584bd1ef1208e179861e8f9b21ac07987e88f4f01ac033841d084219cc485466784523692113c2c90006245c20a88d8800718bc3d3800305de16f42f7882b11ba199c0328067044e108441988f48ccf15347c08666844f16e403280670f1e1c7c0b781e381d210da001c7a70fb2000c3d382b903c602b4054806711ea127c41141e3857218bc032801d0022173c41588dd0bce17a40f188b3044e2324039834706d236c2113c47b1095000e3d382b900d6019c24280030b9e11d442e882b11f211ec0f188c9082222ca001c7a70572000c47e88f5105601a403381ff0fb204e473b400385721f443f990331116120c7308003044e240c20a88cc844f1f3414d806b00d207fc77e81ff08b63a32001c0ab00d60194034801b00ce20dc4768909000616e422d822691170bbc15c862f0b9e179c242888a916312e42db8f78911718bc2de8609057202b405585e9111615dc30e488b8a56212c2b4485d80d6019c23e84748f4f1e9c17782b90c5e02b405480a10b9e217424f861d0e2a0c8a42ec2ef00ca019c419c47d02e9208e09c8e868fa302ac00d81f28f4f18bc15c85cf0bce17a43e8884b0f4e1f36419841510451e9e31785e70bd2212c0f187a711ca231420888b08f4f212c33385ef0f99078e31785e90bce0064008801b089e14c40f181010f4e374c6ff484b80d6019442583a507b9212e0358065003a0044425806b00ca158c1f0484b86da0f723e8c2b90c0e18bc05580a110b91f362dc8e85083e3fa421a87a7089e212c07987d1068e1f32425c84f068e212a441cf090949089e14d85ef1cee35f471382270be61b7416782b503e639c242ec28b064520762ce87b78e3e10d233ac48307c1199e2b087b68633127c31142c9859216d42f783190b8e176c3be855b0e950c662da888b0e961df42ed85c511050b2615c881d104e0b243e1806500320044033881b020e03cc6f78ddf02b63582164c5c705de0c6215cd0330572205c33a87f505922074333829b0b8e209c3e1881b01e620be15686cb0f0e176a333c81d0b8e0bbc41383198bb61df438c806500ce05d40b7847d01d21ec441742c98fe6418c055801b03e60c5c18c82c91c4a199c82042c98f7e40341644319a0c602ac00d81f3062e0c64176806500d2019c2df8565049618240e7885d02de0b243df485d81d240342e3847d0bb61df436187190dc6214c3d8885c859321fc6c682c91ae5418e176806500d209241218565203d418626f90598eaa1b1a826c29501da0ab2821c29505594106032806702dd19d633a87f49fff0bbc8014fdf8a4a202a6b9c06500ce35cc6c64ded8b8e170c4444ddd9f421b8a6eac77d0d861b8a6e9c7f103ae202a6e8c1ff1d1919d615c88170cea40343df887f03fe204a6c5c4bb09bd23560358067092a11d243fc0691bba21fc0ad815d1bd921fe6ee806500d235740ac8d8a8f6f155446a467585de02b405580a900ca019c0b781750cea03a423e887f1f621b24365871f0f6e23143d888cc8f6f17bc2da87b690ff17bc2da884f10a621742b08ffe85730af481682b890df0ec42a2483f81e20ab43ead0350f611ede2b085f28f670ec422e47b1884210da15cc2bd0f4e0ae4437883f10fe0a5c15686c90e3e3fa444147a78f661edc3d380f30f611ede07780ed10a51ece3cf87c701e21f5215cc7b300320af400880ff206601a403387b1112a214c14d82ad0d821b3446e85cd0216375415c47b38f7e1fd400c82bd002203fc055801b03e640cc3d987b690af37446a9815b1ba51ede3db829b00d2019c42b82ad0d823f7c6ea810b056a23d409c8dda9bab37541648dd090af019c42e88570272042c6e84fdf85361b3436982cf027223d46fbc5cd1fbd1ede14d80670f4e1edc15681390d8237446ed86d3056a0b3a3d9c2bd00d6019c3d98477083a0a6c81c87f090bf1b2438f84368f670a6c00c801101fe11e423d87b310be0ab4364871f1fd223e23d9c29b0fe20ab4364871f1fd21ecc0358065034210ec6ab8df7079a1ffa81dc5cd021603bc2228fd5086d40e621b9037855a40d63658720a05b019400c801100ce04140b74e2585de019403480670496180c0ba4d73a05a0ad46e88e2502be35ca819c0a900320472816c06500ce396c6ed815f1af13a362f7806900ce0b4c67e8e8ca04f0bb4032801100d2006c7d590258c72092a811c55503fe0b4c2a3875d0db11dae3b58774a0431dd43aa84dc9bbb019403480671af639740af8ddca03f004400d81e49f3737042a34f918bde1d2a730c54f0ab620da6f8c5ef1f21363603280671aff35fc7cd8df102ba36326bfcd7f1cc137863658de09cbf01940338e5f1afa057c6ef501986f20c8a445c5551115404e14b8fe0a01b00640088106a0070194033848102e919363268436908703cc4215001815602841454fff8842383e707876e9ffb3a1421a4fbf8b6a175c3be8fa78ea21d2c2c884de9bc31e1c2eb4d7f9bc2057c6bf4f9b82b2056c6b14d9582ba36527ccc04101213e462aa81ff0f1a1b4c16641c98392072c2d94f898bf617d415085b303960b8a7b5c1bb03e93d760698efe9eab031c11a80909ea710141c54f4984ca0a2a7a3c5571d793d16210845e9e8712ec2704f419e0a)) (q (ReplayFast.packedGroup 6 0x202a6e5c0bd1b9540ee20f903a9de7034c779465980521962102c25b0409431e23e90c6a19f07140fb508587d24212820c19520813e360148f8c9c4f120c7134f438aa23d0a47ec0df11f91f0e2a787c29e8f146c7a34f1184ea3c42087c049021d428606490a09f6f0b9c7db40e7832a039a754c6271d51232601a88c8866f065419b4fdb8c4e3f6a717c3c30782008c19d8e2f0431433630185f70c3a188c2d482d908e5432e2cb8462a18f052423a4e6d8c0a180c6e0c14908e616c4171490d80be01843ca48cf880e09c405a48a5880619c241acfd105590b4e16987ee906316ec2f787748ffb16ac16e42d385a620423c5c1d7045d0b4e2a682d30ffa16ec2fb806300c220d43c585490f86152c2b5880d0b2e20ec41884851efe241420a8495121920c62fb883b090a15947bf882d082a125441848358a9a17ac410c5bb1b811ff62f585bb00c60184736805d00c23dc42be822c85a716ec2fb854d00c6017403082d30aca158c46988210bd637042a487c30a9615ac40685990ba6187c3fe8f7104591ff6179827f114a37c486342d38ffa16ec2fb854d00ba01844678567106a24642f590cb045a09fc4568dc10bd6017c03180610a921f0c2a5856b101a16643c685d30da6187c16982ff1135432e2f58f708ffb432c3f585670ff9432e2a6806100ba075c11790c98d6a3f3c35c85bb055616542f950c785fe2242862c5eb1cd9430e17f861ea183099c0fc50bf803e004c0f250bd837607da85dc55709b942e620082710aed42de3148620a16b010c08350b3869a3d0a734c54f0ab2155c64f4d958ab62cba6c3cd871b2a39a2642c527190933a629385230a5233a2852c52115154266064828ea12f2a24642c52915a131fe28d85270a4a321246ecc830a4231fa073c0e711b912ce06284b2a12716cc1989091899a0092842c32707920ed21c3c507070d1ade0e186b6a0ff00cc1cb84db06a941ee4d589c103ae26b283cc62b0639240e0648902a0ef016402b80a720e3005c1c2506d8aba1372835c2951ef141a62418178a01b057c8065065884210d2711c0291c451de60da8778a0c70f1c1b4504188da0542819c1df09e140962de84509b0f057c0ac8d86a047063421f8110a01b08a403a4feb84fe0c527eac5570be53ea617581729f1b057c05c80769c47057c711448d805202e42464f81845201e27aec4c509d53d660ff8f649e7f0bac0a84f098d960ac277ec5d71fd60ab2762c62909693aa62e785e49d1b37848214e878262041273bc58f055939963be86c32085397e2eb86450ef538fe26284ec9b2314f429d84c509e11dde02f8776891b057c2464d839b0639940ae8d909b07057c0ac8d829c4f159c04583e49c4b0ca41da4185830a3d726f6c77d0d860aaa6efc1d70abe138a246c077091a03e2358c5cf0d6127ee17589fa9bbb107c7f34dd38aca3eaa6e8c5650c1136ee078843a9b4b0a547544d8d9f960aaa6becf470cef4164155411383de19dc0894d7385e23b124fdc47d029205ca4efc6c30559266e173831e92d711f43044925a06a3ec2490c56509e524762628514922f107c4858fd51f8d242e0788fe8921318048124903875601623bcc2530ef123f60c8812b022d23e623e817891eb00d4062805291db00ec6dd4387880a0e1a472c3d3065e0efa46ec46b1fe923661758f8091ab0cf42d948cd808a0dba464c0c500a9231602184f09183100419e83c091671dd43ae85448e671d74399488b8272408a43fc7410d81134e2db86c10d9619143c384d30bad21ae435887f126203c44fd487f81da03cc4cd486b92d6277c0778b9e82c71cb40b1484b85ce182241dc5d30c3920de2e185d6904f18c47d4480f806e015a405c34b100b12ec26e47f38b1a163c81c47e9890212c23f2c6050bee0c7a3ecc4c510951f0e2b684bd0a891e961788567011609223cfc35b06c60092049c041012510763d2879f0b9e10723cfc54f1025107615c87a50f3e1fcc40785cb0fea0a6c00185bd0bde0bb4032801900d2006c3e1880b0aca204c12582a50fe212f427285b30b7610747bc47c3901e17bc2db84b9100a427440147a78b7637723d2c7a50fea000c176806500d21e9c29a85650496073c40b8ded0bae1df436186e30fe11e9e3d282b9101e02b405588130aee15b479f47a5857214643d287a70f3e1eec40b47a78f4a1e9c3ddc521101d1e9e2e788168f4b174c3fa85ef00060bb403280690f4a16d4292880b0aca204c12587f10a9e073c6ee47a58572146440b879f8c5e179a2f4c76f1f9e0aaa113c5b50dc1000e00187f482031c5c391844480070ae481987f3000618c47ff82270bd220ac7c687c300ca00640088067089a040441387a501de042c42b45e9857218c47ff90330bd21f643f281ff1f1a01a4226879f021638fa2f4c2b90c623ffc2f481391f1a0064008844d0202397a00ec06b00ca00740088f5907b917a615c86311ffe1e9c0ff806b00ce242447e847908ea11dc4768485083a16a481d85e9089a1eea3d3c0190022173c2f4844d020221fa164c0ef1fd1089e0018fff0fe60b2415c883b0fd2089c23f87a711aa242a3d3c83b0ab63ffc3f4829b02723744492422791b201cc11381ff1249089e03280691b49000e164800310761fcc14d85ef11e216e411387a70ab61dd43ae892503fe37c4179862b1066) (ReplayFast.packedGroup 6 0x48962948a28a44716d482752218ac22e5290fc2df05c201a490b521d80ce01a4170521b85d6485c0129219828a46e290bc2a10546009290ac06700ca05da901c2e105be01a42d592029fc316ec7f05151a2a247e2909c2ff0639484613f8b4aa41f17b42f58ce2a41b303c6048bf11832482e2438f7ea41317b42f58c52a40f17b42f58c0c984f1e1c61351e5832a4792902c6271e392f4e57e8f2717a5480e31582ff1fa60b84900c2710c3d47fe2e285c718013e260a486eb077a18347c48024a3fb02cc24f51fb85ba1af42d951f98c560bfc31051f7865e0f028fac5bf054213242d951f3993a104c63e51f18bd647228f7c54f0ab62cfa8e9c54f23a547b68f685530aaa2c928f6cb4b0ac2329a591c54f164547ae2ad8afea3d304dc7b65153a2a613ba8f3c5150a2610141c251e5815e066c7e951198ac64462375c5bf0ac6236235ac1c103bd08b617586b50dd60c3c17982dd02f207f4036822ca203440435a51e3a06e3fa27e4cfc9016946c60eb91b11f7d47860748172a3bf17b48eec5c7229946562f69194a3b715ac2c151d9882a32328ebc1cf098a475628c84eea3a7156c5a551d1a36605ca849c5d32125473e39887271f8d2c8e2ac855b164547368b58c18a3131c9c39851718c4e45c286ec2e721ba18ac8c451cb8ab6155c5a351c98b8a45328e3cc53167e337c606827f03ae3692873d0e70b12165441751c58aba1e3a8e1c1d71d1105860d08160a383109422e51bf83ae28628decb4122da303a8ddc1d7144146e617182df04de0852873c5b521cd46de17081fd1c8d17662da85d8a36b0bcc1705047a08e176a41ac29501da20d40b251b381d2410a873d14d0ede163c87351b18b1e443a65fc5bb1d112cb62dd8cbf219a2cb287ad0f5042946be2128b26a35b3d8c65751ab884a32ba66bc5c30b8a335a3dbc34b0eaf20143db8756a35310848d3c41f199946960eb8a0c9fdf120c7f751a382da092a8d0cfa31009467e0788436a1eb132487a518f8d96463a8cec34d1ff9466e1a58434a33315543c75197826e07f4171519588423ff28c9c2950ee238328c8c34d1ce5463e2c782aaa22b03c488a518d8a3243360eb91429cdb167c2d085109c5f180c7368e2f080243328c5c1fd0d15462617f87fca30f40dc21d47798ef2356a8aad1550ead461600a9050829b053418384730b52188242fc41f10bd172e14a85cb0c89460e2a8855515d538a627984ed06ca38a28c0d16b17f545fe175847b029211cc2d685b11f7213c41e98174a2fb16e46008c11083e1554707517b90be410a7fec5b91ff945d62dc91750f1d45e60368230a2ef075c6f6cded1ed1458e175814922c545d638f890aa2e740dc485468182161c843408122a2e3173c30e44e18cee13828b7c56b0a8945b60eb916b852a0aaa8b4c34d0aa616e43c7876f21aa1c2c3a983d1044642ca6e0c47d05d6370246ac33b11a93c2678485f2a2cf0b9c0844b218aa22c828b2c5550aa62b828b1c4730b461822744ce890be5458620080b4a2bf457c2af855d1645457e5a38561193d2c862aa8553164145760799114a2b74164157515984f2091288ac7f32229455e2cd8438a2ab1c7c21d487f90fe152a8a9c1cf055545462d58fb6a29f1b24365871f0be6164c21c514d8b761b8287fc55321fd452e742843aa2930cd41fe83c0a28f00ec1d647fd8ffa18828a2c13708c1450e2f584bb0aa245067d184de9bdb0a546f648b38bd612ec2a888b2a27f03cc70a513d9fba3fa289dc48711051d1e25287470bad44e61768108a26f16d42db8bbea26b189c86c51338b8a1b82898c2650435446e05780b1223544362ab910ca25f008400b8104a25b107c3b1512b81e20ab2894c5bd0c5a1822345c5510d15449e0748d72a24b0cf41e24e0189061df438c8e00a24718a441d51218c56187288fc5eb097a170c72f4fe39fc61902809c5ef0b76404a88ec71f0ead432e20082712235161686585850b0e152c3998462a1971e347238fd72195072e0e581bd09d9446e10d8023078920de2908836a2330d7c3ec51178322037c0a851158bb6444e3be86c30e32435a888c1cf068213c27eccf631fb23fa2887cded0bb9437617f90dca21b1494827510b8efa177273bc74b0ede1df47e78e770bad440e29584c52205442625c851b0aae40827aec52b1eb9441e7428438a20b121c48b51038ba21442880cfcf056143fe25e8e469da303cc76850fd88421a247ec84349da3068c8218ed1062943be20f90eea1f7167c3044e3b883e38ea86ec62b21b904262de8108a1f30a5441950f786ea140a87ac1bd09e143ce1a58fbca1e3145c289852f070912ae22484aaa1df03cc71d50ed86be13c271dc5c51c7543ae1b083e49ccb39947b450e986ca077427850e79f9e0ab2872c5b50b722e8a871cfcf2085391e2f58e46a1c31df42eb4e179bde128c70b50df8b6e4352405c5271015437631186210ba642e286dc0a50146086c00f814ea1b3173c3104d4f81b2041a683cd070946353a86ac5eb0aa2435286bc4370b360ab23ccc5ef0f31435625d8e46a1a7155c675504fa09e17725b2c5ef0bd62d92868c5570a9e2ef26bec51b1af904f605c813c8417061c105478981761e22806c0bf2019388e05c8e22921317f448444ad832a12b2859c55121653e060158f80803b11fc00e480b8aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a5c55d919522fe0d0409b8f8909dd247e2dd85eb0f1a1d043c787350be61b2c5958c8b187e32c413f83b11f0e1f0c1798cb9226a13142429145123d2f4e2f58bf717da302c5e9842105e63dfc2429134972b03c48b94b598b6210bc8dc801511892bde175902d02923e242df85b323ea0a8c3cf817320b613ba417c6270dd62c7c2dd85190a6214ac5648a97105e17ac3a587690b06104c2b68c7a923f0a548b582ad1227073c074922109d920be50c827f14e908460788fe083a3084441781d1172e10545dc41d1842220bc8728b2303a2238c2f5841516b1238e20a8b9491c32e845a985eb1e5d0746108882f176e17ac8728b2303a121de17f9202905f084417580eb029220bc470847d082a47b4653887717e12386417821123da16ec075814908fa0bac67385eb0ede3f3c8e88c1290f70ffc1e048778bd60d0e14a8342905f03ac108863e8d0f0a548f0882e8c7f2c8c1ab448b868e3ef21abc14908fa0bac8f090e6868747847f040eb842203ac872916506862ed49168c86868703ac1a18ba304222e5c5dc90e508422f0c9148f7e8687084407590e5068610548b2922d16b10d3e14e866f01ed0d0e8b2922d03a344cc5d3418981e21ec2075c211069e07440758ac281eb0a547f040eb86ae10842dd920f23da1e3c39a871f232a10dc07480eb01ea2b5c0c48343164a0ec47b18b3a868716ec90791ed0f1e1cd421083410c7e1dbc7e782eb02ae0b1c43b883310f63db41a18f7f026e017c245813b0d0e238491087d891c3247c807487b994a1314296915290ef1084906463f85260a5431f91e917e106261a084210b7647b4907876f1f9e1e3c39a8157058e327448a8913168a33741a18f7f026e062431f813b05260aac91e868686af483c2dd91ed0f1e1cd465e8cc5191e0ec48d641d1842207445918ac10bd647748a685c517fd0746108834f03a20d5a385c6330dee0d520e8c4210bda16ec1c782eb0e161e3c3b791dd232a1c7c39a8fcf0efe0d0421b80e901d603d40e8887b026e3e2431f82930bba21dc15548bd839e13ba43dc4211eda176c2ee8f6723ae335a43cc4c509dd07461a082eb09a22bdc0e881371f123d9c43b85dc83a321e443d8689064e0d5437b863303a23d9a385c5ed1c3918fe1759236898312143104357a4760d5c5488aab076218fa017c5bb0bda1dbc7e7916b005e0a543c7873520d6130c260463f8b7617b43c787351ec647745f943d1834a0c521abd23b0bda16ec1c7815709a20b1c47188e1165632ec64583b10f1e1dbc38587351f9e2fdc14a85c7055a0aac0ea81d10982165c214842b1c8e18cc11186f706ae0f42260c5ed1efe1d8c7b681890982033c31f434f84220d3c45e8c79172e10445c54c79869e084463c88bc990f3cbc5ab4c79a2ca48b48728c7908223cbc5a74c79a2ca2d667978b50917f3da45a948bd97262e145ac8bb9173a47cc5d7434f84220d3a3cdc48508b90d3e0ab91110f360d3c9078c7923da16ec2f986cb0f1e1cd438f815719b610842dd82c7086e465407580f5068e0d0c5f388bf117a2c6c6438f7f1eda122c09d8687201f18ec0e8916a99b73d846344877839e47521a7c5bb201e0d3c5918cdb0efa3da42dd920717be1e3c1a3871f086a16348a6434fa01e17b470e84210bda16ec1638cdb232a1e3c2f991dd0efa0d3c1a383430e3e1cd4365887710ea2f9457a84371eda3dfc075848b02761a1c7b3923d83a218ea807d00f1646325c5f585eb23b9403e2f6923d1c3b153470e85c7201d48f62f691dd082e2f6a8f9c34717c3171c5f0479ba3e6326c58f879aa223444491e8c710822323a91ed23b1f2e48f48ee841117b948f68ee8be8a22348ec7cb85bb197a3cbc5fb4c7998f2104464c4e1d9c3a15842a98afea01f10842dd82950bb61df436187190ee20aac83284b7222138765f7855515ed2f8670e90648c7f04ec807863e8f3716ec3c7871f23ba2fb45f0879b181548ee91d85610aa62cba91dcc8d0aaa2c7291ccf7b1e8948de7c48fb909e248863018172a2cb45949108aee99bb32743058cdd1eda339a8bfc4211ed940ce00a802306d1336e38c874b0bda164c2f590330869326e2f685eb19b5163e61386cb055616542c786e0963f326c2a98555163d326e64d8561168540ce64b834718ed36562a78d949f2f17b42f58cb486cb120c2b1808706ca0f927c4c5af099246e2462c1051f51182e66e84211979084637584830ac60bac10881490c16184c16f82e10b6216bc151806908ee3e240438365118a05da305c56322fe431a108c6eb0906158c2df903306ba0d7c1b282111f2e48dc90b921b0c16007c0e590930a7548de032806b07c1427e20f8ffc8c170bac90b921b05ba183c91b4211a0660bac1ae836509064854375835f242e486c91b85d30c1a183c3058389243e0b740a0821120d2020474b909ea46f007c21891f4a46b485c16e41cd839a084405a50f580ce006c8dc50338ac640cc37584830ac60bac1f2923500ca021c2d5860f21ea0b7291ac4830ac60f9491a8065010e47d490d4997932e1b7c4cc50f5a1ea084490d523585d616b42d8843109e205147dc50338046005c2639032a3cb173c17f91f91fb6101c24f80a923c948ce1e1923187fe10048b8522f897a15b42a3522d8bda17ac5d9522b8b8e17145aa5229890e2eb2913c487171d) (ReplayFast.packedGroup 6 0x45c417984851efe16342158971023e3bcc15d88830182102c0ce90068577012c15d887492e316dc459856b22e212142f58883034a262245ccc2f16da17ac2db89670ede3f3c2088b0322da2f32017c43b01d6259c2de862705d625c40178c9f19020d1c8ca874319bd00be4b889670b7a189c1758157058e00bc544874308223252017c5b9084200bc45bc411153100be2f58b8718c622e445b8be307620a547bf878d1fc212143a0802f22e2162c8b7497192ce16f431382eb12e2269c3a18ac097130bac3a18bb2934f2e245c88527134d2e461a585eb1ffa107c5494b898bd616e43b78fcf0ea62c44859834d1ffa107c5c081d716291d0e23e874296fb2f9458c91c3171125c65b585ed0b721dbc7e7897116232c445ed916d16f92dae1a5919493072dc44c1920917a22cb607880f4963f16dc1d885ed0f1a43548cb8c7896170ec41a6906521fa1c7409b875d23160b8a21dc2eb105e16f431380eb05d610ec2278ea90a3214bc2b4860908fa2c2c5608b1f17362ca441f8cb296430a546be4b1f8b72259c5188b1f157a269e2f589a696173aa428c8b0b1556259c4ab91530b762cb458f8c3f14252c2e585841515392c2e21085b90bda189c754851912ce453458f83b116161d2c7bf86e9090a436417984a306212c2e2dc8b0b17aa43e462d4b0b8b720d34866880516161d3c3a087c2963f28448668a98934f16e41a691a09333173c90247438ad2182221dc43b0e8603ac31382eb0b7a15a4304847d154510ee3a180eb12fa2b042dc89670bd626643c78a950e3e10ec4d19175199110ee1a68dbd0876075c078895c93332ec45d28b9113270d3484f497d85d6052423e8999163e38d423b91b909360a8c633474381d6259c17585ed0e8625f46608c8b0b6e1c8c3c6497d92fa17b44b383b11326269c2dd878d0e961dbc7eb87451f9e3d8c4bf8cab22da2fca4d3cb9f173216dc212920a932717b44b38c4116da2f3c61d85b709760a54212908892fb2e346468b1d17a616ec3948b9292af31045b68b05107f16dc86647438bda259c2dc89570e8620fc8ca878f069a1c7c4d3890b19a520fe4b88bbc8e87259c4ab84210b7211642e785bd0e8604dc81b8293107e46541a6920b175120fe21085b912ce20fc8ca8f7f069a121c4d04971869a46524b3cb2122bd255e21085b90bda25f43c7876f0e3e3f3c21b8957034a03c4913888292af264c4b3895722da25c24bec5ed12fa30d48ba8b6a92ff256459381a5090e12924afcbcf12fe30ec21291648e8716e41d8917f18f243f439887350e860d343938c7b1726257a63dc4210b7231ec2528b93090e2cda81bd1b905c6007c81b5165890e473c36f5037804610c40e44fd98b6e450a63ccfd70e8231e27a7d11d09c536f62f585b91f4642ca6bac34d0ead31ee0d28c4918f62f52632cfdb171f09c410a4b1f802a007c6324ae1868e3d3c1e58dbc91c703c481b420982e608240ba43439d5235d435841d187623f62080c41f020103ae1a180eb173a03ac1a181d10c4e1bac8a940eb91c60bac075847d06862edc57485b902922e9c20f8b930e3e2c7a471c1d1171e0d0c47181d115c22e3e31386ea95c303ac1a18b8f082a2b8287fc71923c23fa25c7c5b908fa05241758b930e3e05cc0748fe9082a2e3a5d7c5311d512e4e2f5919881d72e4c375862701d51bb632586ec97270d0c1758b2303a248b48a68bb7175e2e4c5ce84210b724794574862716e609fc87f5153882a2e328a6c415145545162b5848522e14446059827106314416203849ea01f121480750ff8e963dfc3748485061e403e17990d8863318ac18c4fb98ba6187a7c4c56b05e63f6a7b3d1891ec5391e13f8a729c3b0ffc1e14cdd84fe1daa66dcfd708bd335e0d2888298cf0f0400b8c65820a05ca5acc7310e3641921a1c1d106860bac4174af7829221da489c2eb23c90d0e0e882eb0b9e244c23e814906861ac47548d7508a62bdc4ccc14908fa0bac5ac43438686074431386eb133210545364bed84fe284a4ccc34303a2189c37585310a56146459185bb18ce2fb2489c1d10c4e1bac1a18c651226335a4cac2f322690f464cc899507a1335e20a8a94997309fc50b499584fe2ca2489c6270dd63aa435889951226322622782be97a732245f48c87131d244e2dd86270dd62c8c2f6878d0e821e3c39a8913026e31e42dd85ed0f1e1cd436f8a92922716ec2f986cb05d63e245e982931fc2244c1554ca5808205da4cacea917da113c20a899499172fec656899d190f109463dc4871f8d2656646899517dd31e61d88f6d08c2165c24285450ad645c24cacc91220a2652632c5190a6214ac59185bb17da17ac3a5876918f231945394c798b7617ac3c6874118ce29b41d887c314f1319e2f5874b0ed2319620a8a1104fe160c20b856d18c930fe1d885bb0bd61e343a0878f0e6a17cc36584bd21fe15142b591711fb61214179845d1f0e166c10f82aa97db105420b8c6697a73e248dc8fb9002a008c1b484ee963f478421b48c5802a007c462497984fe349248fc01f004610c21a1c1d105d60d0c417c877029247921a1c1d10c4e1bac58f82eb105e1ac47548ac90bd6247c23e81491aea0d0c4bc436386c613ba4bccbf715fa45f40788978923f16ec31386eb163e17ac3c787350be61b2c41782eb17a60a5415581cf123e)) (q (ReplayFast.packedGroup 6 0x2cf609b8149160632da58fcbfd1b4a45ac115c2f30d8e0b8408a81fd04552bf66228c3b16da2c1462185c503ae157c29285d715ef3dcc6c546e18b6e1b824cbc7230ef50d6660c8b0118120d64607467f8b9a19fa4bed0350871244666d86c08cff042c2f4c97d08bd06760ce8ea886c3107c4d2402f86c200bc0758ac486c300bc33f8bb718222d0c0eb855f06c2326c14a85b70bd10d861b082eb15ed0d86017867f18ae2d0c175827f06c22edc0eb891118220a546d28d7d05e633947ed85751fa61d0e0a0899686c31d0c017867f18ae00bc33f8b4305d609fc0a48bb703ae2c4c6088361236a36924bfc5eb12fd1d463ac87510de21da44afc30f1f12160a489c1d7052a363233fc95f122619fa574c2eb003e4862573c391088d26962e68fcb22d52676322874f1b15265e31390d9134e127a33fc02f0b6e17ac2a884bb12be267433f8ae9167a2bf459a84210f6f260c3b7467f805e17ac25d895f133a265c33f844f0b6e17ac2a887750eaa202c3db8b848cff15442f585b71d52146433f4997805e269428c8996934b15442f585b70cff433433f8b72933b16dc6588b9d19522fdc4ce84251347173414a8fca9343021c834499d965645b45fb42b388fa052417583bd0566485a4cbc2bf0d61262e3a98f4692bf11f42de80eb05d6189c304895f0ad1262614a912a93070a542e6876293030a542e6912c92ff0ec48b449758e961ba47f549718976151a4abc1d7220208ba417c54f23950d0e2f591a0867f075c6ef822f0d721d62159c0fd010e05da017c2eb105e00ba108c98b17be31dc63680ad852a17ac108402f81d616f4017862711b202b4159895f067e15344ab8a771436189c2de88d90a9a120c20b85bb0c4e0bac63a85ed0cfe3c9c28c82f3068643644d38141093d255e4ab8417141d255e20b87b792ae075c2dd85f30d9645ac520433f8a9a0cfc20b8b86867f0cfc4b889750f6e2b8a4bac9710b6e48b433f49718a4e28a24afc6270b7a236424182eb02922c7a4aed16b20b2362a4adc5ed0bd62cfa4abc5ed0bd631da33bc1d70cee362a3dbcaef15ce2b7c21087b715d519fe13f8f270e960bcc3b483d1a3b63f6a1c0c5ed0bd6337a1b0c2a105aa319219fcb6916f22dc45ba8b6d062b0d2c29384210ead0ace05686270b9e114c78e40ad805e189c2de88d90a9a03ac19f82b3089e02b40a48141026e3aa429785190b760d845c889a705e60c541c08ac10bda1e3c39a86df156d0e062dd85eb07023e1c3c785f30e6a1bc465c831109463d121c0c381141a17ac2dd90cd0f1e312439a86de870316ec58490cd18a10c562dd8f97062a310c7938b2e862b255c2dd8bed1f0d02b62278ea90a5e173c31385bd015a2362159c33f005e189c2de88d90a9a03ac15985ed0bd626240a48381240e26948e38ccb201e245a159c5bb0a9a03ac4628989026e0c541e8878f0ede17cc33f871f0e6a3f3c37882b308421b7c21b80f112b626848b6897485670acc4d1897722d6075c4ae42b381e2242c0d28fe502460ab41598bfe87a316ec4c1878f08421c7c39a84370dbe03c44c0431592be16ec3c785f30e6a1d243788997034a0c541e8827f12fd257e4af8c3c918b0bac2418149118922e6361867c867f0cfc51c4381995a3e5c6608cb51886267424385b719ad0cfe01786270b7a23642a680eb070204dc0a48141067e113c754852f0bd60d845c889a705e622e42dc8a31144e25c4581cf7b0dbd22e65cf8b9b17322b8c2db83598dbe1cd45c9433f870205040a48067005e189c1b0835905ae0cfc5d443618c4e02cc5d843598702052431385bd01d600bc46c854d0bd60d842dc813706b2269c1798a31084222e451349a78c4e3f6c20390d8917317ac45c89719e4e2b9245cc4870dbe1cc439a872717262b647e3895486c325a45b681a5134d0d660a081491172051403386270b7a127c5c890d912e20d641b08431212525c60a0848305d625c47a043818c4e16f401788d90906173c1758b03068614bc056cb5917120e0405480ab015a2e421c0c62705d60cfc1c080af17630c145d4c49f21b10e067e9830717210cfe15182a124620cfc1ac83611f490cfe2d785b109060f74043921707020cfa5c8c49f0aee45c25c4c2eb206d2d6624182eb163f2c4c2d88b1d8ce60f5c0ba4b1389062c4417590f505c60b7c13783071f912c4624d83bb08e92c0e4c4802e934f2e7c5cd8b990b6e44ea4c4c2eb0906231646282a30411231617588c5237122e62e785bd117125f68c4844492e302041ee48b990ea45c445bc3ff093d21d620088d507891386344843b8e661512208c439223a2012017c2eb105e00ba205c1d70bd10aee5ac8f44805f00bc21d80eb116e2a220cec2ab0a324182017c02f087603ac4b3819d18de102c20882bb0b221654646834909c21d0e07586270b7a0bac3a144e1967e075c27042bb8b6e0aea208c6270b7a03ac5c4440b8b6e17b45d082bb8ede3f3c597825d83ae46020cec02f01d6259c12e80eb087600bc0ce85eb0b6e259c175876f1f9e2dfc2058149057611f41a1918d1625102e5ef916d162d0aee4be8c6c833b259c0ce825d882217ac2db876f1f9e2e345f4916d1639067645c85eb0b6e259c1758157058e1e343b78fd70d9a1d047e78e8316220ec458f8c7921aa22cc7b18293026e07f42b5825d05c2) (ReplayFast.packedGroup 6 0x16dc240878d1fae117c2318485075e12ac1b683e68d7b17b42db81d70eea1d5426f85191d521ac4269c44d057d084635b88590b6e0844017920f09a5084642c800f0c522ba417590f50b6e16f48f7903710ce23142d982f3096e471c2f5821115f62ca459982950b9a4272108c5b7219a14647548449089a149c10846b790b2003c3148ae905d643d448985ed111a2bb40e6c87705fe47e418f814105ba187c24b86b704ca1af410a8023037a073421883c5010223142fe8f94911b173c2e98bc315e222345e04aed9226003c31482eb21ea16dc2408aed005e2e8c5e18af113022e4c38f8735232a10dc1a080e91f5204dc0a0868908be0ebc24283e7060a1882576c859001e18a457482eb21ea16f481b882f026e050443388c50b660c1425b8af715de2b8c210897f15ca2bb428d856d0eae2bf42704af785d6003c31485bd21ea2ba442c903710ce231418282f30b6617b457b4afd86820ebc1f34af782820bac007882f0b7a216487a85b712fe2b947938af396f222345bb4ae5801e050417584cd2436021c4d28497224a41a402283e6934b18a43f44981884246aa4bfc331067a0f9a489c859001e12045da8bb323062e949168b9b083e18a47fe834b096a11245c148c5a3f6187a45fc5cf0ba6483c6718b4119c2223628d856d0455219e0a0862905d616a4218833106760f9c182920105b90f9e314848107ba02041f387e890b3003c31482eb21ea12040a4849505be05348639163060a38bc7e68b1101691cce3998f6c8ebf16d48994709981a45dc59f46878b6e309c36582ab03ae256c34346e183ae456c7a1440b8bd616dc20546a58a8a1ccc23044cb89964242068c5c701a11a1e8ee8afe81d7075c14a89a4805f157c2a88b4a801f00bc00780eb0d0e2d1c2f585b50dc22cda343c02f01d6003c2da868707021a9466986e1905e44ca352c3810b6a1a92343c2eb029211f43708bbd19a630542e286868dc316d42f586a58aaa3cbc5ad91c9180500be00780eb005e2b4231fd05d0835182e2db858f0e96465426d910a8bd3256c2db8b0d16122bcc25d8421069d13660eb858e89a73e848de43f58abe10dc21a80e909b645e48344357972e45b45f842bb8b16137a115c55f0b6e1d2c3c691430ed21d042c1821f12e1043657b85dc81a316dc14a8645103a134c3bd82ab09b6175a007c0d105d608ac43b8149001e326c2db810d23fe0aec6678ba71802331c2a884bb052a40fa15dc22b001e0bac43b814901a2043464d85b7083e0aec1ab84d918210d5e64d85b7069e12ec5a1855f23b90aee0078a32821b326c2db802f01d6339c6688bb90c16304c41784bb0f6d0346175822b10ee05240078c9b0b6e00bc65d8cbd165632a46588bf7097647fc21289131739003e11582eb10ee05241ab810d001e034415d8b39180e332c2af91de857716dc2f5855109760aec210834f16b22be21a7c5c723250aee8ee8bfe81a30bac43b8149026e171435280d10abe154459f40d18b6e47c459f8c0d03ae0a5415586cb184d003e1758877029204dc17f862b0b6e48b4915800f15ca2eac5d2855f09761084706872f0ebe1dc422f8293090a0b7431181fd0ad6151a007d22d0d4a2ecc5ab85510976107c17f85b705d6216442d8f690efa1c643af87711fd210d4149829d01a20d341a2835105ba003c0fe87090a8e152c1fa83b4821b0d5c11582eb10ee052409b85b7005e03ac0ab920f021a20bc15d8b3b2386302215dc41f241e16dc15d84bb1606338a15dc76f0f1e260c39a86df181d043690785b7175a2ed4434886717862d7c20f84870dbe12ec2e69165057617a4398834506a2043438d8763069e3fa21abc22b05d621dc0a481370b6e2bf41ab863f1f2e2bf42db91330b6e2c9c8e18bf28c7f2e6c5cc86df0e621dfc45f435785d621dc0a48f97005e2cf4657422b84560d5c31f888d0bd61544370488d968645dc60846e18b6e1dbc8998fcf166a45b4600463f84560d5c2db8bb7174e17ac26cc55122650d5e0178aca8567107c25d85510bd616dc3db422b81d620bc31f85b704560acc1ab858f03ae0d664ad910c86af18fc11582b30b6e00bc075922d1d86413a159c35705d6052423e86e116ba2eac7b490ff0ef908ae31f822b0b6e00bc90782eb05661dbc7e791bd06b2465425d84d923990d662db920f0ede3f3c3c7871f237a108421b80e906b245ac4c181d716750d661ac920d026e120c0b942b38b6e2bc45d68bb517862e4c243897f0e3e1cd47a28b971fd204dc24191e084572c1c31f802f05d6052458f82b318322d2c908829503ae369411582aa856700bc31f8b1f0b6e17ac25d876f1f9e1d4c15981d71676260458042b3805e052423e863f216645ac5f8888d162623142d882b308ed2c7e2db8b5f175a2f0c2e6841f0bd612ec7fe8f79069a0a4c5898b96960f03ac417863f163e16dc5ba8b85160e2c3457985c5083e17ac25d82950a4a397a5c2c5b703ae14947df90cd0b8e2f5a5bacb790dc348ac2f586e0963f18fc2db802f189a317c5bd841f0bd6154425d876f13062f6257ec55f0aa22cba31fc02f15fa2c7c31f8b739f2e23825acc525219923862db910c8c7f03ac417802f15fa2c7c2db88e10c7e2c4c1498525221a443c2f581d7165d2c4e0a48b12963f16dc1758caf166233145d1855f0bd6075c59e827f163d))) (q (q (ReplayFast.packedGroup 6 0xaaa2cec5bb21c9152e21f818489c726048d38cb68287050c23944e1852e37c2071c0e30b6513665b381ff1785133e2da911e881709d40fa43f5825e05ba1f3c08b0ce90f462dd8798877301140824361890244a206ec0db01ba16ca1acc5e71912179219cc48306710c5623e8470857710bc23942b3885a0f02117c7150c3d08b67ca866b07723e72115c4810969078e8a38050839b07f41d7854a821b12ec2a2402f805e08ac0f1810d0baa0bac43b8137029208b42d591f9090a0acc210845f0e621dfc0e6422d801e18c417582ff063a0c7c43b81450292050424082dd04ca085400a8023045a3d541178634845b3ffc31884810fd23e741f3836d21460b0a086c02f021a08ac149882f05760acc34385ed045a2bba15dc5b10ece003a115c22b005d08b62db855f1e5e08b2159c7091765078e5d08b2f22ee2fea086c859105e00bc0868b730b6e0d6411585b7001e120413f81e3045b13645ae422b8bd62382086c02f10b220bc08692090a4a20bc2db822b16f22c340eb876f0bb21d4c15d422b8a4a20bc11585e915b908ae904800f0c520bac2db8481045643342b58b7115e6108441d8b6f0eae12145b490a3169a19fc4b2410d8a4a2db46218b0503ae04320f1cf2f1ed2164c3be877f03c608b2108c421083e311a0e6c5250bb903ae1a686b6805f073407585a5001e1204175802f0ad207aa017c5ab052616c4007821105660c540078fff0c6200bc24082eb0ece21dc17f91f90932125c907831f0c3e0c74242856b04d60d8466c8ce3183202d433f84b5010226a4098863486c304dc25d83611302138422f83af0e621c6c572906486c316dc5a08ccd181e075c1b04315801e0a4c2d885b7195e2cc46628bfd03ae17ac25d85cd0ece32dc4c08d8c856718c42db848117462f0c5d68b5f0bd612ec20f85cd0c8a16743a7872910162e2c85187e912da12147e24211852616c401785b7001e0bac3148767241e08441598b4b23863062159c02f04220acc90785b7090212ec1e889810816428c18a876f12ba17cc13f871b219a1ae41fa440b88160aac15681d701e22582205c02f0b6e3e821e8cccd083e133a159d20f195e2cc46628bfd196e10944334211a41e16dc5da8bc3175a2d7c4c084bb211103ae075821084bb09c4170420983ae284a075c0eb001e18b417584812252153415182a10b5e16ac2d88767041222fc17f82b2841312ac104825d07a217b42108ae887a3314c59f8c7703ae09fc1a585270ea2138a12ed22d1756107c5744209988631bc5978ba117f609fc29381d704ba369436382f30c960f42075c00f0c5a0bac15182a10b5e16ac0758209117e0b5c159c31d063e414424083570c5a3f6c4d3826b0aee0a2c0408635096a04142f1801723cd03ae075800f05d61204894854d052616c43b384ab0566108420586e112bb108425d85eb0b6e46543b7834b162a260c57a46e18eae2b7a205c40b084212ec2f585b716d62e048448b4e856712ec2f585b705662ccc57d895f162d0ace4b484bb03ae067422682b317be25dc1a580f10dc10ace159895d0a4e31ca4b4c4bb0bd616dc5d28b571706257e20f85cd200a202a3b3c4951c6903ae00782eb090244a42a685ab05262bb40758a128dcf15b487b40eb897617ac31685b715fa03ac2f2851915ee2e645b68b5304fe10942e686450dce1d9c4af40eb889211344b489a301d6075c13f85270ea2362a075c4bb0bd631ac0758bdc92d312ec2f585b717322db45a98b7f12d209fc21285cd0a4e042c2ce87510e522b9c4024afd89762fd45cd81d7033a2574224852718d92bde0eb819c81d7109407549a38bd630ec6178bcf084a149c4d14aed801e0bac24091290b62052458e431598aa0c546194ae98b6e3ff41a58b7c95cb0d041f349a38b9a25fa4ceccdb0f1919fe20f85cd021619fc22281370e4a05cc0f1c71903c5264e316848113250826007862d05d612041048993889a12d24bfc4bb0b6e075c14a899c9227109433f47578696149c3ab48c58a5e17921abc62d06ad22fe316844d1d35219e25d80ea8d7b0bac183814105bd03ae2db80ea8d6f0d2c63444cf8b6e303c4d191bc895718a42408357889212d2117c2ff0c520c7474384b4839b0734175822f04220d5c5988b4b16162c921abc22f039a08444c085ed12ce16dc17584cf097612ac2f9876f0d961adc58583568d6f26042f68caf13062ff2267ccc5233a329a255c22f039a08441758ba316162e5a117c1cd12ce2164108920f196e33344c98c9884230bac00784810ad244a20e6c8590d6e07342e788bf130221642e7920f005e17042db821116962c0425d906a842316dc42c85cf241e00bc3c68fd7117e003c31482eb21ea075c10881370282117c2318485075e08bc1a083e7060a0b741388622845f16dc3ba87551ffa3d0c6624211801e18a417582df0c321fa20e6c859001e18a457482eb21ea073435b800f0c52120410885ed095600bc1178b31167645d48ca834b12c2428c58d422f8bda00bc2db878d1fae1dd408a8981001e18a40eb822f026e117c24287e8845f2164007862905d60b7c1718fcd206e0c1c0fe8f050bfa08bc24b806d0c3a10047ca44ab85d6003c2de882f21ea2ba442c903710ce16cc25b81410c52231418286bd111a25fc57284cf002a12aa446c421235d12ae09b85ed0c52) (ReplayFast.packedGroup 6 0x13143e887fe8fc323a44448b110fc11ffe2f685b50f1a1d043a5877d0762174c289856b0a8a162c2ed47c79036211c13f87c68fe30bac3f847fb80ce1fd617388768fdb1efc2f688170f7639840ef85b50f1a1d0440980ab01421fd414587fb03fe1fb23fdc7bf076201ac0348f750af63be23f8d003001d077e3dd88170022006c28c85290a421ffc0ef8563170e38fc1af88ba8f771fc428c87bb0aca1f6426280ab003607cc1ce8be88f8f01ac0328865109e1f1c1d880731b591fc63f887fa8f7f01ac03280190022019c3df80e9020e2e2c403847d02ea11dc17582f10b5a398440188170b6a1464421882b0a4a0d0427588629087439c40b482ba296214a401c5ef0bd622723f8c529102d1efe4038813102e0194033816f10061efc2da85eb0a9e20ac3f8876f1f9e21cc42187f490e722a4079904310e5210e17f8c2e90570194033816f10061efc2a785eb0616210c41587f0908702ac05087f5051e2f92415c8170b6a210c899882a9087205c2da8bed05e630bc4218c06985f01ac034806705c20b9430385b108ed200e032806702de1efc2f787f1052e204c4018c118a9e30360798fe08f771eec40b4b799b0e2de2603cfe1052e1fd2600c48103d510ee1d88553087611725ffc41514212fde11182211bf922ce2db88b297eb159c7c24bed8ab63c9a001c2ed05ce000a5f2c065002201a400d824317ca07920aec15d1b112dce6c18b7297cb0194034856517c92fa62e9851497cb0ba412440a9815602a45f4481797ca205a5f4c00306112f9605080110a323aa4358813300a12f8e034806705d20b825efc2e705c12f762b18e28854b008c01082a497b7158c2754b9d898a2e725ebc5530bd616ec21283b113061d842a24b1d9c622c747164a0185e228025e8c2db0b6525ce2f5854f044d258e5e88ba29257258c4b980f312550b8e2d286010bfa01a403282e30492000a5eac0f3135d2f4e292852117752f461a68b96979f42342894bc38b8e37848b54bbd808e3ce41b64bb9a37e2b125dbc59905552ece2df85bd0a792ec62df803903ca06f40f086010bfa23241bc824894032ba418f49ff8abe46c2478d00509b90d0e2a883428f9b28040798cbc8cf327fc07889e0864303a42ff86010b7a48543e688f085fb19e415a832105f91a962a983b10d492eae1e487c297530bd47b2830f03fa45625d3c5eb09762bca5d2c2f5174317bc7c3499584f226525cec26d0a2d11a619d84690789208e2b58822973739cc8704b99841e3eba355c0150d552e4e2f6876e9723159427646b9832a1ae2373c5230dcd2e2e301860502e904f60be813c971311e424081508123180c3038248806b00d404847b3884a1eca5c3c56309e52e1630085ff02e52e0e0af81591af12e062bb84070c412dfe138821a96fb18ac4b2862096eb2dd40ae81591b1d2dd66c0815f1cc52dce5ba8d66912b2dcc6ad4843908622525bccd6b1bd2056c6fc4b779bc6056c6f94b759bea056c6f24b739bb6056c6f54acd959a2b4428d8ad496e32b448dd8a3a959b14942908acc8d6b00e435a4b6f85de05d2109c1c904252db60e1850903e92dae19483f106f90b3e14d82ce96d3066408d4b5d80c2017c6bd4b598242358237dc03b00a60e9c25a465b8df6196a5abc03903ca077c2b284ea969f18b425a4b47898a14ac276426d838609b40f94b418192415a1fec03702090cd61fe833507192cfe197887a967b11e424a847293bf03c44ef434f8b760d3a59bc5f71eb92cd62ab85b71f7e162c2c49140867b16b42398477067a21ea582c3ff077d07560ea86e2932b12ec3aa875d160a137a441c74b11061ba4242899506212cce545856d15192cae2a78559153907de106800e838f071c0fb4b29879241fa593c3f106520dea58fc85f1f61130617984c0963b178c7194b17a26a1152356c5ab0b52052471a82eb0d592c56066842708892c4e0a482eb05bd2c4607990429617437423840d581aa033421b4b09852e0b3a583cfa320d919162f782970c89193632685d6856f0a6c17a82b6960b25c40e781fd04892c0e014900c82230484088495d8c56257219cc08b06710d5e23f8356821b154408649718aa225c257fc6310fd12bf62b390e8900b154440240bb81763e0257dc62d1d5d196605c865895cb189c57242bb88fa0aea3b3c5650ecd2bd62dd913695e716ec83548338bd620ca1efc049202d0f761ef860307b904460bf8110830b017c0c24aef8b72452a576c5b71f4d2ba614282830169257e314847912bd027e022809e91c7242c14b88e295cf0bfc18f828510ed2b962e7861d04ee436256fc03700a52b762e985750c3d26a60798fb09347126425849779fda3f447d8431384fe0c4a4b4c3bb08e12596181830101691f9631483010c3e09ac3f2495f892a12c24aec2e7242523860d184a490cf153c2ac8ca690b3093412582830435202e01d80568f33019c035847681230314048463585de18d23b3c4c903b613b23abc17902ea036482d4751804a051490f474f832a05ba38ac21f061d1c260fe864085c7019c03482e28dc317ec0bc46679dee199c758464980d6192235cc19b05bd0aee0a382ba842f099410b46b783fe0b32343c04709d51a160168dca81bf064406f81168cff064c7fa466b803e1a12324c32f00490446066811089b3136457845e98c92)) (q (ReplayFast.packedGroup 6 0x37da115c6310455312623f81ea988f3c842eb4c458ace375a620c5bf1ba1137688e84dc987f075c6be43bd88f6158c1de835d07c51336266821a986b01141b64c338216048a399c3b10e6615125dbc5b91c1d1d562e385d88cb717bc14d877086a700b41a9865b00ed137e2dd87750be61d543658bb709bd0fe602683f8984b05fc0d44c078ba6125c2b9861c97cb0d7c5c34b6d80da088433342fb85f60e125acc27305952d0600f802320662f741b64b298452088475949558ba61882474c3f31e2d00f60ba803d02e52376021803f02ed22e60ff873c902f0d34208464781b20542091c0ed024622e4821438799d20e1a0e1c59f03850fe640b83f90c8d22a601c8056913b16ec7c3487785fe269a439c34d20d90d8e262852d06c5201e2fc83e48ff30bc40b946ed9e7e0b72189c27f06261bb42c147e180d609d48b0440b881636bc6cf821f1b511f460ca88b68f2f18c4177831c8e7b153c91747018aca13c2370c6cb0ab617ca331c5ed0b7248e21f3c56707cd1436177831e8817102c77d82231d7d102e11482211d6d0f7e2fc86e0848f0304123438798fe23721bfc0410c910df606382351e91071605281f28387159c413400b84da41241254007801613d42868387000e357a005c1c51ade2db41ef8d67038a35bc0e18d5b09fa2554003c3df1ace0dfc6b881c51ade077c6ab800704d61cf414780b51ad20c2c00583eb072a101c1948d6d06fa060c25187010dfe1a7438881af0836047c79b81ef807601420e1c3df1ace0dfc6b881c51ade001c13a840b0a1a070c2c081ee8a1b07145f243df86fe35c41ef8d5f070f0714403418b84ca062a1bfcb41038b07146b8837f1ace0e8c1c380171152015a1bfc7e11abe23a40058d570a1a354c0bf804907d635ac1d58797023e2d644058d6507221fe433086ff0cc61a8c1bf8d5a8f2f35ac1d58797115225023cbcd6b07560e446b2889d101507163f081c48e7b10041358b088d470fac1c886a28cc70fac02c88ed00ae02946b2801507220c940fa84f506f90e6e196839a8a97029c1c2450d800e21ca249c50706690f7e202800704d62c2400881df214235ba1bfc4f509fa35bc1d58796864f09ac2bb41e98742197a0cbc01700a5001e0038d67165235aa005c0c11aad001e0038d53001621da0c2c3911c85002e1f580071aa606446aa805f02f60c9c6ad804b1aae03040cb8d6304be198437f81851ad5001e1f583271ab6012c0bd8d6b1aae0304003843f1ada066c0ca8d631aaa3c0c12f82b500be19841ef86ff023e002c0c2c38f07560e9c6b78ea51ac9002e0518058800f355c06083eb064e356c025817b0146001c6b181931aaa017c00581e9030a198437f837f071e301a0f4c00b1aae001c6b1819b1ada128c1f583271ab605ec1298d5f0cc60e3c1bf87010e7a124a005c0071ac6064c6aa805f033635b46ab83eb018235ac1938d5b014613d427e85011ade35c428683ab1ad2301c2a581e90015001e6ab83eb018235ac1938d5b0146097c00384fd1ade0eac3e88d608cc7198c6b54c07823e016243bc0a310ed2fa60e4821a965302c405183a120e20152193c0a3015e07cc00a88a900a107be1458d5e831708cc145411d832e0472089c3e9064e0eda005c40100d609dc05a81931aaa3e7c85c8d5c80130c9c59440078316012415a80070cc240bc818800b03dd001e003800902252f966b78b6d814e028c05280a116122552071c0e101c52d062bc8d6e9613032405a48898302095438248078b0235ba286c807018201341f480630fc2357c474850d0cc206040c18d631ada15f430d8d708fc335ac1d586638fc23582286c3e90dfe2c9c060804d00c623a42868d6d0306128c21f86631aa635ac39e812b01be355422d84908a1b14340bf817d11111436474804d00c60fa4060906f0e0e1c146b5889d07d2018c1d58fb31ab214346b38b09094223b402c8d650146029c3bcc23f210914362b884f50a1a1de2584c3e90e1a23b46b28f370722106a474c24f04a2094c12b8d5d1ab62db46b848078722359401d8d6b071e227402b41c58afa357a0e1c1c30376090c1f5804d043a355c0608b0905da092c3018179038a0c5c6b041c58386357403081c50366007c6b182dd11d2096c0a7906f100e3552584c1c303762d041214959870a029c02a49558b02357a474c1811aad22ee8c2805488d30ffc23447bf873a1efa444c8891aa522a66b5889d82663582439c8730235222676b8d5490ef0164439c1291ac121967208b0887370e6c1c3486385e201fc0bc48438bd6210a429cd09079e33b2423c84710a6274407889c890a703b40778ae2908f256449480f312a9050e23e8142908717b42f78c2490570f3c1e48d6890370ffc1ed4817864a3b72287c4051e22143c011838c902703341ef4807a0520812401c03d020d1ffe02281068ff724e44a280f3124d1fc6006837a89a7179426985e68fdb06542338152833f1fb40cf81a5034226ca0cfca75033e26fa3f6c94b127e068c493473f81ca053a341ca27234a29da09dc2ef0205034e06986550ca2195c80d86830d3a1cfc840813a8fc303243e8c13300b11f1e06487bf807601523ddc0c900b10a3607991571fc1077e40b8fdf03be1eec73080ab0142204c3f687fb051a1efc1e387f10f8e205c2f685b50ede3f3c29085190fc2) (ReplayFast.packedGroup 6 0x2d561a08878886b10d42c64b198a9e156c58c44358b2610d2577cffd15de107c0798b549d6f1754642485f81e6217a098c13106393ace05791fc9d630bc46204bdb86ba2f6a757cae918ff0bb418f491d8ab231fa021c03f008605e2196c4c5123a0cb48f34ca38a42328a753c4810c623f0a413c565104d2d262a7855b1691328e2a7855919453a962908a369d37180c2754e998a422aa2731c5211cc53a1e29490a49cef17e40ba40d781be035a739c39d03762472731ca37138645745544e619152202c27948e181e62eda362c8e109821b1272fc4790c1138ce0fd8f6b048930a62f78c2891f30bbc47c4cb9848a32e41244cab802602146554e2f833602d2714c40704d602d2712c44b1d89383e2ac8b929c1b112c6cf4e01880e28022bac5750ae602d26fed15d154d30a62f58c2881af035c5bc4df58a9e2b3a6f9c5eb159d37ae23f84b49bd30bc46f1c08b090605d26f0c6310645376e4a08c33150537562db902082c7058c231497183fe25c2619c1a118652e065c0861e8997174c26585b29b67233c30f4db19b660f2c1e48db09b673ca41e78db29ba302a44b24dcb893215dc3114dc18cfe3fd424c90b69b7b3fd45b74d8385e2360a6d7d0b1048936b60c981729b530bfc31591f9220a187a6d2c33702a20a8c8fd4b0b892a2c2a6cfc4811d89365e5408a890aae2a0c5208a8d1452107c2e68ba69b1f42545464985869a26126c6d12720852cf6622802e8567125459e82b308e92c7e0798b1e9b17159c7d5430f861e07f413c87a49b13320c911458d9ffa16341134d878ace44e2137c21b16fe09bc30f4d85890a35d26c1c5670116092a4cac64b0aae26542c14d818ad622ca684c3b11a1104361d8834d0842419438e87170eba3f5c086914508b931ce639910a9af30bb419145c38b861762641c5eb151931c6175896a81d731c40758c828a8f11e42a340ff854603fa664c27f141d2bb624a8ef08ed32bb43b44b0ba3f216a423c8b0a8a8f1254664442f9b8238d4107842e859b174c4aa861d05e615ac16685990a8d35d62f68f7c822f0b640a940e381c6045a373c4bd0dcd193614a80e91df916262c485930c9921be318831c8363154c43741ab81e645ea04bc1b1012e06aa6b8d11d217535be2428fc686f70fac1bd4d698a4235a26b6c29517291c5617a87151ec935a62e18d689ad715b451c4d698a9e15b46234c8d852a32326b3c2f10116159c1264d6585e215941b04d638aaa20ca652c6291f712e6e2ae8b9a960f157425c8b06808b01146524d618b6e4422109c5b305b6084a6afc96520f135762e185c7149d356e13789969ab32da46abcf93226935561af8bda9aa7073c5f24c6d98da0ab42ca859b220d34264028e99021933b683484830c0a0f9263bcc7714052ee65dc8a3299d315e42c08f2499cf12cc81e847f0d75339623c843099c7321469849599b6a057c74e454b92b200542a54c85990a149484b4c85990a2a3a2a5c1f301660e12273c21f1b2d0716196839d0a9506ee0dd803909ce0712670c05d00c63612172c2e51fe9336e17482dc80f30fa41e5841b20ba01e25d0c5591741139e85e8cdb09cd30f62128c3c99b7336c85e4cd199a2127a66dc03919b52d5e2d9842f885e10b401244e789ce06ec01c81e5098a2d5a66dc1bb2015335e2b38f8e99a318a430f44e787520e740dd803903e642f413a90ab09ce174c2884ccf944209fc53e4ccd9e4615f47af443b897a15b421d4cc98c5212ba662d0b50ffe13c265cc03f03c932de2ae83d0996716ec376c0f31e110b9637682e4878310041e048cf80d2233a39fc19305ae1cfa658cdd50bad32be17f883785ce0b723b6c8370eda1cf20e2c1c500a92fde5fb8006995705bc0bc847d0cfd32a630185f7096921ce1a6915510e5329e17889c6993715643c643438b6e0d0a64cc19502a532560788924991b171c77e4c8b8b6a39da5d1c48511c1267e2968e3e926b1d1437481a5126a3f924b6c4c50e0124d626084a4826b0b0409a46d18c0e17ec36849118a9e28e20dbc13912223ec20dac1b7036a3b62492c9250f6119e649a867901de03b45d14935933e24d4079896c8667068c2f782f5066532262f79222859f0bd41674c818b7216ec5164c7f8a9e323263dd045147131e6871868e84b7097c12d8ed498ef457466049978b5616942d88be8823b038408e44438b8a109424385d7132e110a63ad21d1fa531ce2ae9190805f13440174c67815e319a603c3f11c49044e1e48112838711fc0e1418587d6061245dc0c911752d763148c06832301745ae4155832205524bfc55f12fd20762dc881c8b0b17b42c2475185d61d4242cc2ed10b131be2a88d748b1f16ec2c744118aa21042305c5ed0c15309e2da8c2698db16e48a74c6b8ba243c233bc5550ced260e2dd8982867f157c19f478b8abe1e2a4abc55f12ad319e180911098cb11fc851414d893a05323e8c46d0fa1318e23f85631d4d14761d48e2684e709cc0fc44dd8972147426e4b9b869a2e6a62dc5b518ab10843c791950e6a0f2422e4c53883e380246cc00f0ace2362628c5b10b5247e42358fb695cf18ac1738ae6962b16d43a5477b837a2dfa350c5d1220624748568e3e89bb13747de4445883e17142ed90470efa1dec38c87231fd23ef42228b15006205fc09080f7018219b43504c4d8536))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b42e382951dfa03441a7429d93ae03cc59740d19d0a28e406882cf06a2171c056829d14f6175c3be87870d861b5437887150c521baa14ece8501a228e42e380ad086a175c3be87870d861b543788715059e3a1451c8295015a171c06884351dfa03a424082eb13f605cc59187550bda0a7464b4435859e25ec74285c7015a175461b8c4b1886328c61885d6859f0b3c74280d11472171c05685d70efa1b0c3c386f10daa1c5453d42cf9d0a034451c85c7015a175c3be86c3001e0b3c74289c486a3171c1a880ad0bae1df436180d11d0a28e421a84d514062c4466044d5815a171c2eb877d0d8627fc4eb8b11165d10d621a802f159d10d62e380ad0bae1df436186d50f0e1bc438a43519d0a317474280d1161a02b44ff8a3881a33a1451c829501a2171c0568efd069f27140798aaa868b17bc3aa42cf96222aaa14fc8c90499034674285c7015a175c3be86c301a2363451c429d8b8e02b42eb877d0daa04dc167897b1d0a1b0c74c87190efe17542da85fb17260a7421a8755068e320a14ecc1d029232d2068ce850c9a171c05685d70efa1b0c74c866f01a20a7414f85ed0bde2f8464b429d8ab20a7214fc5650b8e02b42eb877d0d863a643c386f10e321b541788a391786073c5d4834f053e307c4fd8cca853f107c14f8fbc853b19bc06885650b8e02b42eb877d0e323a142ea8a391786477421a81cf06820d1c2798c8305820eac69640d18cde171c05685d70efa1c640ab8e8512f6047c2da8b9b11a6327c64888d1083e3ef41a883450c1617c426a80d113fa0a743b8460b8b8e02b42eb877d0e323fa40748a39193e477430585ef19be2f864fd8c1a973719bc2e380ad0bae1df438c8e851736334c7f480e917c239a43af4be1985227ec1c0466f9d0a2aaa326ce850b8e02b4337864d1ae519be7428c4b0cde315c1788be10b7e314e2b28c00986303a43be8719091617ec6184be19d0a30dc2e380ad18ba2e6c621466f9d0a0bc42e380ad0bae105461b808b18a6310a1a7c42117c20a7e1a78341096e13c2125c06900ca092a14ec29f053a19ba4fec7190b8e16d420f8fe90ee20a7c07b4099919202641264211842227f26c8c54f0e9517ee240844b026a3b5c0b985fb09692e1e2b18d91170d1e7e3cf87009d3346cc51c464d8c9a28e25fdc5eb0aa21d524bdce871d3225ec51c911517f53a667438e9912a11c568b58a1f0e2a299a74cce871d3228e2752c557159d3a6605685c70bae1df4361898915563a1e0568dd18a9e3742742c54f1ccb17ac79a4e63849644c41264df591ea203c0bc4df39c4e19241f34dd18bd6488a66fc0ad19be31cc64b46b38e061aca267c07f0169052e20f84ce803300640a546458b76191242ec2ff1ba110be42e842e967b120c59e4b4180362d02679c0c119e52f765ed8bdc822f064c08b4d5b8bd628e25edc4c717b5338602f8ce09aa70b546ad4ba78bd63e6a40bc551174d134e2ae8816830f18b426940d3830e034a4bfc5eb12fd1a8629586a08e67154c3994b6d84f22db25a0c0151681222605f8888848f060c12345cb8b76172a679c183214d1e9e2f787a69967487491a46e78b921b9a0e6cd83039a0ce2651c0ad147232345284c658ac613b261ecf130afa3d4261dc0ad184f210c91148cd866223324c7c34b0692263a608c5731abd3016040906896ab0c1c1828f4095df0c1c35c895493fb30f461d465b826e05248bf8abe8b1b18ac290c2ff17010ace240863501b22dba148c41f0cb61df2056c0ad112a1634290829105661d7c52348958bd62942148c0ad0a4a2932056c0ad0a4a37cc148436385d605e2148c0ad0a4a17547618df523b902b614885190b1a148415980ad0b8e22542f785eb06c628e4262858f0bb6073c3be887917221c641a0800f086a307244ac58d0a420acc79a42918a422b4c2f582911d490ace2a78ad322322caa056c0ad0b1a225488c8f35090217b42f58ec5158205245ae82b2912b148456985eb23ba3a92148c5c70b1a14641138ded1aa6328a11ec23d0521151e2e38a46815b02b472d428d889627f2056c0ad1d3214844e18ad3149e0a542f58c10815b163444a91190baa151c08182c316560a3457789b9138a02b44934aef852a2bbc4a28aab01da1bb2577c0f319e630322a3c8950b1a44641b185b508962cac14685470be61b2c8b581cf1952267a2a3c5ed0bd6151c560428d8b1a225488c8b2b0b6a14644d78a4514a217ac742828c93fb18c425a478581e61bb62f580f481a3107c06846c58c6231921b1ce5b1cc60d8c2c6911911290d8e73188950a4214645958363165629444d78a450bd61bb21b1c5c7098a16fc2c681df0a3237b473291dd12e6176c61381cf0bde1df43c286f1133e21e41b18c7b0ba61c643a485f706820d6c90b84351d0e16cc65d89fd18a21b14621428d99662d5414646ed8b6a1e3c38f8aef01e61bb41a08fe9039e21e46024e5b947248ac4b94dfd844e2e0e2e285c7180522562928dfd1381052e1748021002648d490f820d029602d20aec8951706057472d4ec58bde17ac5334e878bb61df438c8227086a3e5a2c6c58d1d0d3ade14a8c0c9b4b06546d2458d9d6e13142c68519244a14a45c881cf1bda29022c6c58d0a522a0275fc5bf0ac631222c6d2251d6e14a458c8c830a3216342c74b55839e2d522c6c1cf0b1a) (ReplayFast.packedGroup 6 0x11ac18a43b981f60bfc2a68c2685231754161834f045f04b40b9420781b20ee2098c0fb0192081a07dc62b092a0d3c18c848305de0c7c07d8081026215341458301042f35741a7800f042e0d3c00785d50521085e4ff8b650bb104c687d822e81f70d3c17783190baa18ac18e84d1092a0b0c0f0831f04f2120c8348b6f026203ec007821712b615348418ff50bba1e0c32585830ad6188c30f846d0ba614d42a18ed292b743ec31081951fea11b41f048f187720f9228ecd7311e2147429e491d8eae041400a8e6291e304b40978f3a8f2f03f44d0477f83c234146858d4709462ee224ac34f063220ec1a785d5005e2bfc24a849709321dfc040885d0f2e0b0c36288c89077022c2b38aff045a120c0458b6f0ace11b47ca47998972172a1a7c525069e1e6441d8bfb0aa217ac5858a4490770d3c5fd89ae8f330d3c2a885eb18ad0d3e51c8a510b8e0d3c746429d94a20a74646476d804205423b5c31901a119de4c789848cb718a44d145c38bda2672093c5ed024d151e2db88f087f30284757439387260fe226ec3a91ce50d161788caa86330c6416780ad05fe39a452c4319859e02b448e862b0a1a0c642b582790a8e39a46234319859e39a418c80ad123a18ac30f85c1068a137442185d889bb0b3c056891d063218ac1a28623090a187c2e985c10b5620dc7db81fd0bae1df439784dd15ba1db432d8a9a868b18ac30f85a90c4611f424e849b0f32280218cc2cf015a24744b38319068a170c17f8c3a8b8715ac4b382ef015a18ac2ea850d04f209ac14580c720f20b0c2b4800f0ed515a6177822b026218d21a2c319059e02b448e83450c362bfc33b43458c5615a465d85a5015a2c4c5d44319859e02b448e8aed0ad20c6417f85c3090a0d1466645c395da0b3c056891d0ad20c6431591211076170a18cc2ef0c56143430f90832116167c60083188b87170416782ff12ce02b4586895b0b852c364b38b0d0bb12bb616780ad123a18ac2b48cbb0b3e2bb433bc00f1751170e5b285c2868b316c4b38cdd068a19dc6394c5b9086259c5188a2b18b628b252cd2230bde296266fc55709bd170e2e18a36868b282c1a28a0899bb0a5414b8a3c92b727fc4ad85d8999b259c6664cd385fe0b9c315831e999b298c2f78b830bb131ce54e8c731555332e2928a1a998b41646ef4cc384ee0c7a660c2a511a932f6033806b08e932ee177896a886b0bc421a4079817a01e260ec11f10152fce2f785eb1839191620f86448ed7210c3b540dd81ba331236ac4510da91dfe24082b31b790b3e3bf8bf301a20bbc65e82cf0c5610d49038cba997b2c8c3bf8895197702b4911477f8efe171c05685b50bae1df4595874b18a717b4560c5eb1581306e2a78c1a8eff1dfc5f980d10b7e159423e8faa8eff2fcc3bf800f0b8e02b45918ec50bb11dfe5f985bf0efe0bc4629477f9646399405685c70bae257c3bf85b5153a383c5604c8b85e205bc11a831e9837156460d47f381e61fcc88985d697e702b448ec91d059e225464585d90b8a2fca645c895059e26bc0568b0b18af48ac2ec4b0b81e6322a167c54f059d247606880ad0b6a171c2eb877d0efe315c65d891d0ede3e442f58f971616307262bc0ad0b8e32ec48e85d90bd6315a65dccbb015a171c2eb877d0d862c444b989c4997728e42a780ad0b8e356c2ec497d81e625f45884cb59ba228e2651c4851fcd3286303824c993f391c50b4c9792a224dc4a788b9127932462a791ea88df11bc1f34c898a9e3a92189c55b062531f647686070c0a10341f24c05881a3ed41244b87879e0f246cd4673882a250a332c35d170d11ae18085d30cca15cc2358c0516f911ae24e846b1fe602d2332c62b0c3a187c24d846b1fe621722a1cf0702ae16a430c86150ce63d2c7af854302d2098c7558dcf01721992603c3291e3e301a5d4ca5912ce322252cca5b14c62ea452c4c6984da38f262ed0c10a1908f60ff8df110462e9a01fc03f0479315e8ec8cba95bb2a845558a910f662a8a0e4c1c904dd0c06315830115b9151e2e285468ed716d43b54733897a04e439944dd95562b3c54e8ad3156e0d342ae84dc960f298420a8a5886070d3458340af8c5602bc05883031b95312e14d88b0988732f41a68c9c986f156c66e4c318a9e434a611cfdd0591307e2a7856d174d0f8e46a83e297c33f5c8e04439a35210e24c5c98b0edd2f0e00a808c8aef2b942bb40538142014a075cb2f01d52dde1d8858496eb2dd45bb800683cf3ddc0f3861e97373e4c5b48620931b054c0c981950c41050e24e8142930f2fdc6fd4985930e26144c646d18da20e2a4cac51b13292d5e00b802300d62d5c1e14b2f965e2e6c6614ba98a4a31ca5cdc34706963282597c3490696323a4bdcf6112f514a62949222961b17b42f78c2294072fa412149fd9ca20e4472a45439eb6150c783415d82ba0ad46bf482b90563cdc70f436d80420db24ebc41708262a5a4c8c405224125ee634841518f9234620b841313211e1e8289011063d0a461488a1f097a2872148ca21142a282c5048a130b6a357414885d68e2b35742ec45438a863d7a285c50b05f51b566748ccc8cdf15c47a991708c9b2a7c1d88ac28c1729140858aa08bf70d2c7a790f289ab146c25c8872886b11f4620435187920f3c6e342cf8ab22fba068c0d11d0e2942068ce851472)) (q (ReplayFast.packedGroup 6 0x15f4776439b91820f0485c850516ad031e8fb8ee080f33ba403c80c71dca124c0e2411782b639c2063c3ed018e1c3c3838653022e07160648eda822f09541288edf1daa03146d08117038a3b8208bd0850d0a116422d8157022e39c2063c859016e106c1e583c91b423b840638edb04ae0e6a03cc079177b03146d044938afa160477684931dd501e677483ed10b202dc053805d00f238e4024818d0e0a2ef203cc0791d210e6e2c08eed07363baa03cc05d1dd20fb442c80a517ba091c00080c91db6301c7728079043a08a41108ead0f263b52603c65f009e328a5eec859016e029c5dec70d08360f3c77086718ce23b9a42cc8591dcd2c0e0248e3890b3029c42c8bbd1dd60e5c5814bbd90b20e3c5fb899d933a3bb2581c6711dc12676064857d1db521661c780b71dc60324062804d07d60e441ca8edb1b423a447708eeb00ba2164329827d1dda095c837817d02fe1dfe73888fd1c7109f60648edb009a0fac74880c51b42017442c865111123b7c13e877e932f04ac71c427d9d22060c13e48d5814e0f1c1e591f71dc9216601d836b078e0f2c7498ee486d702ec7c68ead1c0a04bc7d9427d807603146d0805d1d22032476d83eb009a09f4772832f1016047c097812b1c0a38e4066836b0caa194480d888920463b7c3bfc61b1dd10dae1b58b0309d23ab213ec3eb009a30740628da10796017474880c91db602dc3bf8ead005602ec11486510cae1e04444869d1dbe186c77484a304fa06ba3bfc4e917790dae1b58c35078e3e34702477b8b6e3a7a165c6270b9e45c4165861e8bbf16f431388d88b5316fc4ce430f8c5e14c47c142f585ea0c3a265c5e31e31132626487670a6240ca237cd670ef61e921f3c5d10bc90ef64dc8a2d01da25121b2c5651cc10d7623f877e867301340318c0684cb3c144678cd083bb12f460f41dba42e265a06cc5bf17ea35cc1788de301b209946c181dd03b509962658d7305e2378c06c8067011616fc1328ce906ba0ef419c88d505b6446c78042659ae60bc46f180d900ce0f9c6b3826506ca381c380835d004a083c61542659ace09941788de3099616fc0a4846f17d1132e6b982f11bc6036403385bf0b5216ac2d38afd10b22f7438085df06be132c29d4c2ba0be3fd242cc8591ae60bc46f180d900ce022c674835d077a0ce4615911b1fe930ae6b982f11bc603646bf88598b4e2bf46b982f11bc603646c181db83b637ca2a1c0d118be306417a8c2a87cf0f9c42c84e91c4d0f9e42c83e705e215946b98de301b2373c2a18e0709e20d7c04c4dcf9ae60bc46f180d90116120c2b288f090b321641f3c06b07cd21665ed82f110b235cc06c8de2861f35cc0748fb10d821b0c36986e9061e1902636c5b918d9372e212898282cf03b482681a102cd309e61389ea99c714f467149fd9b960e544fe4dcb9caa0e5c726438b871e0e2a4c3ce550bc6394a35ec6bd177d247648e89869b8f101c2584dbd83c22dc46874d9b852e0a6c51146658baa19941674d939b2637226c6c2ef0b7e18ac4ce475789021d5a6bfc20f06ca37ca2ecc5f3231e17626b8cfe31f61179e2e885e684eb131429585d123ce3fec0598275070a440a49ac0f1126a1b0c38c82ad0b36467a6aec54f174d34b62dd8f9098cb31941674aed95da29da029c01100a533a60ee81db0049201e2fb8806999b05e40ba80d907f91436317850c99570ea44054ca382360464051837689bb13743ec4c8d8a562e424c5c557131507362a885b706863f643ba8341039e1d740e649958ada2652639c56321d9316e32f8ff907b5315e3188b6e8eff153c3bf85449877073c3d34b6f8b7e2dba613c0f317f92fee2dd8f0897ef141c7a94bc1a2ba2a023f8cb1115011bf616b8f0087ef405437e843f07ee1fc481141c1923e07025d4c0b3210d0db6009836c96eb23541df46498b6e19225b9ca4b02162ac25b7c5631edd2d961348fda87170e2c1c480a7032d2c4e2b88f530c392c3677183f71dd12c2e70883911c2513862dd84e08bcf14ac2f34aed84fe286a52cc4c914b115de2bb917095bb2dd41c88b7294b315947314a1f9506121c54248598ece00940ee8bdc8113159400a81dd01122162264c5650992076c2784a0188f6361a4ffc5bd0c4e2fd24d1d0550635268625e8ba6892b156c2dc8c370f1e15ac3948494933b120c0b8498f8ab6153c50f46498b7216ec5cf43e18c920f820b3cfd102cd26160798aac92d33ff42cb8dd492b728e40eb8a1e923b001c5fb82291c15206e4a1834d12890ee61dc89368f2f17dc30283228eff0ebc35d43038b6e0c0a35ec51b1781150e17787968a3b107c2e4881c892b45c420f8ca288d716442c98c832336149c6b843b983ae24e218ac5b71d690a461ba8ece842f01a4032824882d3120485140878906021c875413181a202a629280a881f7126c4b440a9869e0c6424182ef0c5602a42b38d8b204e43ec2d280fb0c560bfc35e91f91c02187a07dc2ef0906159c04585d509a235cc5b780d90a3a2472054c34f0632125407d81310baa0bbc31583230586120c05486090f2e05a4834808110ba134405381331a921dfc02a83a9103505a60968322815317541a782ef0c5604c419182c3063202a40969068815303ec1a78319010221741eb854d05de18ac098832305fe02a424a8483052205a41dc849b042e) (ReplayFast.packedGroup 6 0x1e477480770306128c0d4841b02b21c4473886ff01760612063c0b700823b841c883eb1d2203041e380ff1c0a01e41ff83bb1dd201dc0c184a30352106c0ab81590e1a39c41fb91171c7102de74880790182031c1ff80b6818f031c77380ff096600d406984a70ff211b470e40d3806a12cc06380ff0fa21fe423e83c2818f3a440608079016f3ba40c184a300ee06a40ab84b280ef3b9c03b81e91dc501de34b807700f20104770869b0dfe3ba47488ee701fe061405d814f07ee01ee05b8e3880ef0104770838f0722197c771406d88b20f12024c39107d6408c21f867b0e06390a020c0ff1c0a01046d080490019010619783d300820dbc020800107a6023c03b88e508fa01b203bcee71d2e0e947758401018d01b67738e97074a00041e98f990ece0dfc020808f11ca051c07f87f88093057c748400d81fe381400680cd1c72033c08b400d9dce00341a080ff1c0a01e468a803b074e23b4748812b1c7201b477183eb00f63b94197804902fe418c711404980d602f425084a31dd20ffc3e88e71082a012407f8e05005201e400080770eee034c1278e2f1dbd01ee1f58049017a00a402e83cb065201dc24686550ca219b480d863b0de603dc0888299076e10f422084c3103901b60068e9111da04ac71c817f01fe381403c88a51dd2056c2518ee50796388a006c0ff1c0a00a403680791a22345477086850caa1944336901b0de600341c78391072e3b8c7738eeb00f62fdc32f80f901ee3bb477283dd0866044c08e85410a7e23440958e911c72043c3db8110801b3b8434286510de619543368079079e03fc702802900da3454773800d086601ec07b818f1dc60e8408e865f15063b941ee908518c227d4243816f020e3ba20c7c6850caa1be437f8651079e01740268325030a1a8c1aa86330b92074c28d855705320c5203dc0ff1c0a0334067877e801b1a1432a866d017a00a403d800d01f1056e1cc865e817710fc05d814f887e265c773411d80021efc773811d02f63b8425080ff1c0a01e41d0865f1dca0f247488e231b42339c240865a823b3b9c74880ff0742197c08e8e3911fa04ac05b411d9dc23b941e483e900c6030425080ff1c0a01e4000804902fe388c6d0806519ce055c612863d0d32093c38380b5022610142b78eec822f3b5c73840ff9dce04bc07f410788061f440ca87791dc903fe000901c81cb04bc56f40db87ba1aec81e407980f23a42063c5791dd902ee06f8e3880f3047c00080791c72048480e8e0480f70f3c1a94079823e037c08f800100f201ec77340b7800201ee1bb88ed1dc239c4702815920ea3ba403d838f07422c3406084a302aa10346d0407b8002016203cd09b00032ef40638ee91d22060c25183ed10b202dc02e80e508361c3c38687130ca61a7403c8cf3035201dc08f80010056091c7568fb51db609ec03d407981b6381474880790146055c0ad80ba81cb0f3c46a8ee081b7031c7748e9109460fb442c80b70052057c0aa8ee111aa18fc03b407988b2045c0728e7100f236840ad8e9080f301e422c80e51ce2045c0ab8e9102b2381406d880281cb2ef40e28079022e055c07280a3029e1cfc76f80c71dd2063c05b8e910946041c186815f035e381408f803701fd045e74880c51b42031c77483ed00f2216405b84a30306045c76f811d1c72055477081a7091e1cec80d81111c0a09f477341a7818e3ba4053843f0ce23b8a0aac3cf0c7e1a1208bc0c71dd2041c679830d0389041e0638ee90306128c1f686970e721242071c69f0351031e08b8e9100f203146d080c702b6057c7388e0501ca00dc08340c781923b6c2be8eed0c3603146d080c71dc21a1432b869d01923b6c08b80791d2205542d785ab10b202dc0518d131dbe0c6c110830d009e27cc0d380e31c72042c4f14117818e3b847488859022e39c406480c51db636845c5802d079e3fbc2be8eed0c363b7c18d830d04aa228c616877707d606b677383a11dc5045e0ab80c71dc201e474881550b5e16ac05b80a31a2603240628edb1b4200b41e78685022e195c34e857d1dda186c76f830d04aa06b40d3811f081e038c5818780818f01e4748815510b202dc06480c500763b6c6d0805d1dce22941d38ee3009a0fac109825104fa38140b78029022e01d432880c70e0a3b7c12b861b1dd909f61d3812f101d0946748803b018a36847738213074e21644da42219db63a4476f831b13e1084e0ab815b02be39c46a78e0482ab06040bf8edf023a38e208bc0790b5e16ac2d880a51a26087411082131da901e603c8ee68177191c738407980f202ec77180c51b42055477080c91db6116c02683eb079e045c74880c91db6017444486510b020dac7754155874e032476d80bb1dc615f4776858104fa3baa08bc61b1dbd031e179830d11120c6c45040bb838a01e468980a701760e7c285857080f33ba403c84a31d2102ee2c08eea80f33ba403c8ee3018a3684748805d009a0fb442c80b7014e02ec123870d08360f1c1e583cf018e3b9205dc99d07da21640648edb04aa094476f8ed507361c4438786ff0e0e194c05d8ee506520f2c59388e9076a10fc73884591c720b640aa40bb816e02941e080bb1d5a06f43c98b7f043a0b6408b807a87830f1c1e783c08737216405b80a71a26106c2c083c707963bac1cd8ee487833b8419783c088b7))) (q (q (ReplayFast.packedGroup 6 0x2ec4a68627069e0d5659e89ff127a24dc080836a869f0734250819f06de0dec0e6893f017625342db8882839b02ec4a681cd124e0d3c4a9837f126e280449d8949128a0d542a8895086ab17b41aa437f927202ec4a681d7127645ac365855f0b6e17cc1bdc5eb12a10dae2af87a6869f073405d834f129904c60988952839b24e405d894d12a215440e68101005e1e9c49e41cd817625344a884bb0bd6073405689ff12a50d4e2408eb08177251c05d89530b8a25cc4a840bb86a602ec09dc449175d02ee05d89430273104c09340bb86a6158c1ab81390176253a09cc35312be25241ab81270ac611fc27a8c5b128a251c29183750b7e31242f685cf0c5a24e409c893f092a24dc6b28dd70ff6249449e413992920bbc425813b124e1fec49e898d027237921a9c951066e0dac06c8353129625142dc85eb001e1dd43ae8c9722320dde20b812686d7249c1b789510bd60daa1b7c54f12a10dae4a2893b06ab3adc49c43538ab2156c4a180d9126d0cde339894a865f1f5482141db80d2076a194c4dd133d098e31882628637257c6e040e181c2046218ac4c5191903ee23d80fa8543064c37e42999b4a326204cc3a9013109f6096901884f718c42b442758ab63732131c0a307f106de0798421027206dc260886484b71134115416181da058212ac52b10f1091e2ad85288463238c0d4c127082e2a92093cd9704622a1c123812714d63634131412784622a1c12381270906098a093c30b04aa189c514812714ae16ec1238eb1141e06a42ad8ba5148108c651482311282049c52b8a8311c62a02118c24713260952093ca41151a09542de82470c4e096c53f8a291b2e2a0c1188a8b097a049c4af8a8516662f5a093cd97145209541188a8b151a12f454185cd052a16f4123862704b629fc2dd8a87001e10d45408a851b1e287c20f812684c7105453f425b85d62cf42d48a88848f098c51489b504b62574123425b84c628a44da825b150e095415e8ddb1481098e5408a2914820a5412d8a87136a29ac6418ed10afe303212dca2912be2a145418425136a29043f88d9704aa08c45458a4119061b042e584bd15190956547824f059e365a128c5b50bb1093e6cb8a8f1452093c06c8bc11369093e5478a0f015a156c6c48a8e848f295c5418b1f150108c629585d1008e2d1c2b18a7f150608c420a8a86846328a45208213150235b44a040478a5609d45ed80471fed08862dd876f18da3f3c1a088bd0561084e45f818684170a8465c41b1897a06c2101ca391ab626543ba420185123c620c0c5d10a560cb4277407186b61f62037c3b10aa604e44bb88651f62060436386c10d921d747eb86d30d263db4230879502ca165c214842b0402080c038806f0a8a0fec31b41e98ab61e3a0afc1e90abe075c13f82310b763e84158815f12e907a60eb855f219107162df8dd2835f0cdc5e841ad92e2208c35b41a9999229aa0d3c8f510160f920cec989165a1b242c9871f233d063e5ca859522e90556205891d0a4e21aa05ec0bd02a906164b08af101e22cc20c1c679069e21aa0bec0f51825056e7b38c8682b3100c4c8414f8a560f9a0a3c6290b9e112478e411d9fd236ec1a38a82822f0a5428e41138d0e13b2088c60705ba0b841518b88821f131c27841078ac21dba082ca231412075c52641018772253207fc101121503e607780ed16a503de01a8ccc81a716fc41340cf819e20bc2ab8b5b17f2300c8778e3b224e27a2067c0d121a2033c2a7855718ed033e41782ed0b8e022c83480e9015a3a3486840c797a61af205dcb470a562f6c13a40478aca3d745a386a1008e41f205bcebd0eb21b2c155859509bd01ee13f8a2680f302dc05d807b166a01e205bc683016e09fc05d8079142a17144b9895a81772bb405bc07b00f20a241608d21105e488a046c47f0ed501ee03c82c119960a242928aed1a421494526855b1e6901e61448ccf03c22dc41608eb880ef153c2ad8b42809b16540ce404199ba0ab2018c62b2185006614b888a801b00dc0968104801302941358bce80033a4400481ad071e000477083a71dcd000600c8ee50652000425180c107e60f2420d8711001a1bfc1bd400d800203fc05d843f029e01ec77340019dce3ba40008009801223246d0400981fe01047024001874e01dc1d58ee11dc63bac0048e71032a077c00085810af23b6c7148eec8013077c00c8ee5018203fc702803106520fc402680630002033c0ac800d1b4216042bc80791db63bb4756826b0cba002476f86f7041618cc76a81b3046a085203cc0010b0215e476d8eed04d6414a03bc3a108060e1400b800100a9006607f8e051d2200646d0804182be003200cc0191dc607a477340199d2202dc1e380ff1c0a010477080791a22345400c8e7100be033c0be8159011a034c03b80c700d6000412780b503363b7c12d82551db608d45e1821481a703fc7028e91003239c40ac817d019e017c03b80c7016e0f541e380411dc201ac03c80011a223454713817305d6023412780b503363b7c131825b1eee3bb2046c39107d60c9402680c100621c1433086370cd21bdc37f80f706aa1a8c0e9898a803301dc05b83d707aa3b9c689801902d6182425487d08033031c000806b00ee065405a846d20823264009808d060a006203bc0b700823b841c883eb1d2203041e380ff1c0a) (ReplayFast.packedGroup 6 0x50e31582e705fe314447f81610fce05243568e3502860b8430f8ae7119d0586434805f00ba23bc079913d1b9103e63f785cf00be018c0dc82d302ce078c0b0810310da47e48b380f908ce11946f3416183721ef40f1805f00ba243436d86931b9205843d741e385a61ef402f805d023e07b40f141678f7a0b4c02f805d02ce07b43d081e383f6243444980f31b923f740f141fb80be017436d86931b9220020f6c5cf00be018c4ae91f922ce0af4233846502061ebc0798de683c70af44ae88931fd2225a0e8c05f00ba245451981b90fba2a940798dc9227a23da0dcc5bd0c560bbc0bec2d312d504967b28765056d046e23d8d8a823305f4519410799661db41704101a0e6093207bc025242e2e6206fd2230b2a037a070d1d3199e3e1c53e40df855632d206bcc3110ce03648e940bf839a0402047ccf10c1100b61d19076804f0d5c0814005800a392c15e80bb0442040c0e68027135e26b44dc810b122e37642428d56804f009c1108e4b057a02ec00281cd020600b403983c9149501ce6198d6d154900b605d83c91465009e72582bd017600140e68103044218bc0168073144626b4085903b1bb2121408c8027023501ce3178e4b057a0884002802d01760734039847f1b0e023c4d782c911c61c8451e86cb05ce0ac462b8104811f35b405d40738c5e392c15e8221000a00b405d81cd0206242c47187170d9a01cc4d789b102160a546fb82e71bb20bcc0704073844218bc72582bd000a00b405d890b0e421b2c0e6810320862e540208a430526103400380731412173c4af82ff1f6e47e46578877032a098c132402d8176073408189b90c16376408c811b16d2009e06b84af0026028c23f808e800b18bc002814f07760bbc72582bd017608840168027144628dc516810b076e02fc29885e50b4e037c72b80f71c7a376427e84fb225e394c72c84050ee503de72b80e9081a0dfc74d817881bf392c15e81190236008405180b1071a078a05fc127068e0e2c1ba8f4d1ca63eec08c40279c9618bc002814f057a088408380bf004e2aa205fce4b057a0bbc3178005029e0edc1dd80bb01d2037c05f843508fa03da05fc1071c9606e452d85ef148a0a543178005029e2aa411082bd0176182c64080bf154610940928d591cae14c41158230837306e40e840df81be3a520e8ce4b020e0af405d860b000a0bfc1778e4b057a14340e880e19dae038416f41d19cae14c43dd41b98a323aa2013c0bb0c160e6c013412589fa13dc0dc41079c9608843178005029e02fc17782bd0176107c0788b951216337414a871703f6293c1e58723020e111c71e839b09fa049c2988e56820f088472582bd017600b4485862f000a32045ca82950e3616540788125020e2822092cd65086a2dcc52481d114a102fe2e485cd149d00b63178005029e0eec72582bd017608845158a4315362a44078839f004f2ebc093400587a6392c1dd800507820af4515829501762a4407889df0cfa0492002ce4b057a35641e081571c960af418583cd062e0f5c0028e37081a0f9a002c30b1c960af41dd83c1062e38c472280bf1f8208747228157014a01fc6bb83e71c6e3fec71e82530f120a040138005005a1afc0f28e4f20621aac65581ed06fe395a1f3cd771c8a073c69a8c6904850f5e1e083d6879b0f041e683d783c238dc115841517710f3628683c11c960af414283cd146a02ec3218dd901e22a9a1e6c50d050a0f4c1e08e4b057a02ec110840d03de190c6bb8e4f11f218d41a683cd1546056c55243d38776290c20a8d9f14950f2e05d8f931dae038416f8a3d11c629121e0c22b1c96088415e80bb02160eec521841516e50eee725848305de0af41abc40d19990886317822106ae0bbc1dd85a915650eee72582bd01762a841108357156e153c5178a47052a18bc2de8b3d0976297464a8aaf14022bdc50a435784420eec23f8e4b06ae2acc15e8103145e02ec55080f11b0e078450a81d71c050eee7258a2f057a02ec55089bb02060eea1abce4b057a040c4dd8a2f01762a841ab83bb87962ac21abc22108fe0d5c1dd42219c9628bc15e80bb1542291c3178a9307822acc1108ab6879703c41e4c1a11bf1088607882950bd6154c1e48a830a6217942d38220879303c41a391868783392c5498a2f057a02ec55080f10c5e2adc25d83c1156a17442f2851910e50f0607884d4877b33148b643bb9c960af42b181a687733b341c88ec883f707ec8678273106d03e649580f913ca03c44ed43b784e631721dac1fd195d0ae690e82b8873f047c085839b86ea0e2c729904b1c410e6620a8aa4870b197418f4251815a094451c437f9c7a0e7427e8e5286f7141c244917086df09ac5b2436b96aa336a0f4c5ef03d10d5629886b081bf38240908e3d01be108a1a7c6e314c107ce1788603234506062e888c4808f13142958301008e13bc0c08b4103e50d262f58d90866f16ec44e87a70be609e40e786dd0e1209120e6c3bd01de03c44d6415f90d60e3c1a4834b0cee27dc0768b8c817702ec4a6815f128615744a2881b232a25244af8336826302ec098894c82bf02ec4a68131069e252c31685bd127202ec4a6815f06aa249a0afc34f1296257c4a4847f0b9e18b42de893902be311449e81b71289057e1a7894b12be25242f681cd127e24e405d894d02be24da1a7c5bd1272)) (q (ReplayFast.packedGroup 6 0x1743e580951089026e00f87bd00be018c04d81438d12118c21288da8137200439b86dd1fae17b416988150b7a017c02e80610b72372441e8f6510820ba46248c9b1099016e02d8815003e03e44af87c5108a28cc35481a30d261bbc6db814280b703e402f805d01c6056c02d88a71b9203cc63c405b81c6016c16988150c4e056c04d85bd00be018c35481a30d1e1a4c7e786ef16220c4417991351126375c23384651ccd016e4af815b01c6017c02e81670d921a4c02d416792be2c44552415b92be221c07180f910e221f435480f30d1e1c6c7f4888081c7007c3de409b803e17bc04d87c50b76243436e80e30be505363e4916b0fae073c38d841f13063ef425b84d706821c043ef40e3803e153c3f1409b8136017c02e895f1466038c552409b8136205402f80610d521a3436982d105e6050e35486950e9a039e5d191348137007c07c805f00ba026c3e540e39b26243204ec5b71fa9026e422890d0db61a4c04acdc9114d016e6e48aa4803f205407c814300b6007c007405b803e16f40ab8095013a026c02f80610b9e189c0739231029a016c0f38e7f198239741e28459094612445528a33110e23dc3728d6d01c5016e0a680e72462007c2e785bd00be01840ad81671fb639e4660856b00be018467e819100b605ac24e887b0102397405a85750fc209ac40683351cde39d473d830d09fe3574457416b90ea0a947ce416780be01840a6801f01ce056c0c8861b1d02066c91885cf00b6127c23e8167067a020405a82690afa39d20b3c4690b7a16cc030805f1d020a945ac8e6f18d6203419a85011cf5056e31385cf03cd053607387d1226a2b940c9830881cf007c31385cf00be018c03080e703ce39f2073c01f01ce189c2de816b02da056a073c6270b9e018c02e806103ce369a00fc06300ba01840a681670312039c0be8da719c244d4572867f003e086a0bed23101ce059c0a685bd02fa06442e789ff226a0a845ba417d81ce06240b390cb22e1039e0c48167029a017c02e806101ce06540cd8ce11af6432c7ed40e782ce06240a688b70b9e16f46708ff51e02039c00f85b3093e017403180611b4e02cc2038403099a05f440641898bbe059c919814d00ba059c03180611b4e338416c874282fb12fc0fa8da282cf0bc42de862702f9053617885bd0c4e05f40a6808b02ce017c03081b90312232c44c8cb710b5062602f80630bda062434441b980be01844618893196e21420c4c5b70e6a06248e2884c83131cdc36e87350b6e24348e2889082cf053402f806302ce226c4828861121a1b6c39a868911cd059e0a681670116132431385cf00be018c030923304de39f20a6c62702ce022c2de805b00be018c030814d246639f467f823903120c5440681dd11a61054487418980b616f40b38627029a022c02f806300c239a40c489050b0a24620a6c07f010a0bc423e814d18e210bc11d849b05c20c1405a4189811616dc02f806300c239a49198d010f1a437c7eb88eb0d12241a0b3c62702da0bc42de815b85a618220a1c15b028505964af923282b70bc40b2414381f212ac3f7816702ca18b402e806105d6056c0dc81431126223c0c485d1029e179444d851906960cfa0a1cafb090a18b402e8061121a1b5c36c8727022a1e2c0a188ab115a22844538ddd029e20320a1c05d00c2050a0dcc05f00c6209440f890d0db61cd4344895f10590626175888f112e017c02e880d0da20dd46e1816b1d15059e226816502b70bac400815b108a206442085ef0b72017403082750ab63dc20adc15b01e238540e8895f1131056e02e80610f561e8c3d48143921a1b6408ec11504e903e607c881502ce03e440a815b0fde050c0028449089a18c40c482ed03c604740dc418980be01743e087a3031220a208ec5bd05a6397c08e879d227e1ed208ec05f00ba03c470a811d0fb61c8434a8dc883c711fc6c341b980be01743e787ad118e06266118dc882b703e440a8005089a017c02e885102b61eba0a1c005089a017c02e814310a21ebc0b3815b8fa620d443e41438fde0014226814302b6059c3ce415b800a11340a1805d00c203c44ab815b0e421b2c4c487c902cf0bbc0b2c2d306c1056e00280f11c2a11242de8631023a3fa447988fb0fae231c2b18cba8287050c3478fcf0e36056c07990d682b724e416488548287017c02e8dc902ca03bc49c40f981f2050c40a8167037206243d7818900c6236c0ad887c8313062449c806310aa056c41e418980c6017c34487370dba1cc438d8e150c5e16f40c480f3121a1ea43ce88d9082a1eb20dcc1b911e50746720890c8373059c3da885b11be242c39086cb131222120b3c00500be017415e844f02ce216c47988b511be107c4ae8899121a1b5c36d871b0d26466c2458dc9120a232c6c687da82cf001422782bd0c5e059c15e862f000a113c0b087370dba24344ae81b882cf058439887270e3621544248851084a121c8cd8ddd02ce21820dcc1610e621c9c38d8893112e223c21084872336377444d81678bce20320b0c05f00c61a247b188da828703e448a890111ee109402f806308c628cc39b86dd121a298444385cf12ba47e415e848512261ee207cc05f00ba074407c88690286227c48686db0d2605843f38dc911dd05864348143113e243436c875d02c2246c741892282c30bbc31585bf02f9) (ReplayFast.packedGroup 6 0x14ec632414b88fe18ac30c84b080ef17040a582270b4e020c1008b23039e31cc03b414b80c2314a07dc621080e187a067c26b198502a619883e2812b02b43aa8a50810702a40308381015a488c0678e6880c31dac03080a9012a03ec5c1814b05da127424d862b08f6159c0fd902721f62ba42ed877d0d86081c0e7813f049a020c4b28db2840f1b8c6f68bc883f72e0c5b185ef019e089a0e5c9650c3d03ee04a814b0ed618ac23d8d8b197a168c2cf80fb08e618848908965050a3bbc23790da8297018441780a9012a30a46fe409585fe18ac17380950c3e15ac03080a917060c646698279019e02b46234061859e257c2ea806108a216fc315847b1b1636342b191191096046e056814a80c316fc31581fb1976072c28c80610a5a046c10981c50297081c9118d95122245740a5421388f60b3a08dc62b05ce0bfc42580950c3e18845c0846704b901860e5862b0b7e07ec65d85d502360b9c17f8c2f10960254310849d08ce2b9c030414b8426052c4f785551399084e51c85551391052e14b814b0aaa27120a5c29d13a627440a589d4823714642df811b040e263c91141f583ea081e2f785eb17e631ec2c441cb815a072c2df811b82360b3a0e5c1fb0b7e18ac10382e705fe212c3fa84670ffa188c0e58b8e840f352c0fd8207059e13cc71f8be51da611ec62d8b411eae08647838715044a2d2458c83750a9e2ce203bc077082e2c62103cd4b0c56073c0fac1f5040324446f68c9083f7158c16741f5844e16d42c585c10b8a171c9158251178e048457c41ef927227740778b8c83db172432240998aca02644648a5883c728bc2438a3083bf28dc3718a6483bb16ec0ee40ff8c4e03fa0e8cfe10b362eda0dcc3790f8e13ca0c9c7f312e632b206ecafd059d01be2df80dc803f007c0374191803e204a0c4c01f0e15060600f839282fb125c13241718c3e188c3f690fa82db14d4043853682d7179c2fb8b4682cf064c0ca913482c7173c24c8259057e178c109415b97d2247c10d4047829a2af4023862701da0e3c0ad844d029e19bc5578163193e2afc1ba820082c72924518862706a626f4551885f1621056e023815a82c3132c78d415b8b9e061c2958949155e03b4518815b1491011e51885cf117e2524023814d1579011e076838f008e29240768aaf02b70a542e6810b1546107c4ef8725088e0dd455f414d954603b41a585570a4e0e3c2358968828f00144cc404d8be20132090c555052e08f207fc5cf06b103b607680d1024228c41678d8d01fd04860548abc81db03b456140ff937a457455140ed9462049c07680ff023e0c2c31385cf154624d40a38aba81ff189c07f8ea9175e060428c8aa3157a292455f8557052a30fc50b8ac10606303454a89ff137903b609380ed14e6001407fc44f017503b60768449000a29ca076c5cf01da313c5528cc711c6302c53085cd021647e424280fe81db2abc55186270b9e242c47187190e8a29cc076830114be173c8fc8da905fe0b9c2428195122e3fc420a8c7517d627fc4f340ed94be47e47598520810f113c00240518cce2db41118eb8800f001c01bc40d05da1eec45487970499001e358840d0242058c1428fb5029a07bc02880371d860bb40ef80bb01da0c740438dff1c22001c26d8579079e386c54c865d19ae385c5624087817603c404383191559021e2b38087039903b6318880707be1dac4e38acb01da06846f74121824213d4176821d1d3a0584142815a82c310346da81ef00a23cb401b8e190cb23cec32a83a10dfe1a8c79941218176103410e830b02c23a746da8163050a014400980371c3204844ac86591c92195c83a869d19e63cf20b1c2ed02b5058635882ed159a05340adc62b064505361428fb503de248208ec5d304e604720a1cb910f3e14ea08ec62b0ba6430418f41078a6a31cc29d40f98bda16ec3c787350dbe04dc16f8a6881ab294c51d8ad7138e1e1455640958b3e035404a40e39962306c2c740df869e28ca06ac11b0631025604a862b0b82167c05685d70f06192c18c80e3105e0354357858281ab167c31580950b9e41e416180df0632038c2e980ad0a6a20bc07c831f0c5615ac311848512be2ee408285cf0ba614d42e085d70efa1c6405482c321821064553874701aa04cc0948e5681ab047c06a810702663bd2083c01f02fe0fbc13082b51dfe34ec3af40f982663b4a06fc62b0b3e073c0f080e31646170405685d70efa1b0c06f40958b9e474c04a8a5314762b5c2dd85eb1d1102562e7859f0c562dc4071895f0129038e23d81708137261451d40959596105454f406398e60b3a030c62b0c3e15d429d405fa3f236a417386b880bb054c0a88013020d016e30283d91716081c0bc401f803e016c2e385c51101016e00f85db0efa20442f5854f162a007e00f80f90fed007e00f87eb00ba018402d811d0d21016e071805f00ba20046e487ee803f025402d801f01f2017c031805d0136216c42287c51466214421081a302c5026e04d809500b603e40a188df154a229c0b0872d0d51050e02f805d1b9244fc34788851f9e2c4204dc5bb00b6007c02f80630fb61f4c2f686890e621cd47e7814d0f1d025602f8063012a1a3c3468fcf1fae050c02d801f0fb6216c46f80f32086221204ac05b003e017c02e809501361f6c42d8dc911bd025600f80f900be)))) (q (q (q (ReplayFast.packedGroup 6 0x4442cf8158822303e4064800905060e3c2ff85bf0b3e169430085f50b7a02d408381111d862ab46af8b7d15de065424e8a6901da06dc11781178b7a271a088c0b5023e05ec185859f0bea25945be861f1a7206640ca850f19f6340c68c902b04be0bf2083c59f0bea0c9c0e540098b7e16842cf85bd2106422c14580c700122b3207cc0c90195038e2de8a9e81972ea482f859f0bea032c05a40e180662dc206ec59f0bea032e134826b0c3d031e2df85bd1b7902be5b88cee81332fb47c48c36812b07f42b689a0812328b4553895f029a17b455084250aae2aac25d8a450b9a2bca041c1031d82057c6ff407780662b5a030ca330c822982020c4b903d90066446845e8003174c2e7803300322b342e780330032174c29a80830002257c04880610b9e00cc2e98ad5003201dc27185c10b5601044a9809901e2336466a809509a6070c64940418196000403080410d8a174c05785cf006602440418629051a05a419580c70c06181c30c86150d4e12cc088817110de04743c8812914a6271c0ae80f310ad032e00080410896173c019809112be138c0418629075a05a41a089c712fa294a063c629051a0cac3038619092e013c847831e8133257c019920f12a6242c471871d0e2e1d742e58a5117960ed439e40959812336466a897f1675010600080610082070c23f85d3006600642e783870a66365c56a8629096215c45b881e105222ae2020c0330032365c04885cf0ba62b5403b800112be483c27180830b82219c07580950082147c2a38295054e17ec6044095982e045c66a40918b9e02260198a3a80c300cc00c800112be173c90784e30ba62b54314859d0b82167c618808916be2efc5da8a3916f635ac0638c3715e2024423f85671bae0182048c9631a122e5a044c03318622b5403b895f241e02245798c16811300cc6188ad500ee257c9078089011b0a5445840898a36257c019920f14a2303c5ec856d186e02546b0877b16022fc41a0874106b901064af8033241e0d2c28f843908221c5c2e58a50803300044af85cf241e006404480911476153c0008ebf0b9e257c27185d315aa18a40208b0106a60ba461390131795010625e859d0b820a542e587710dea1b043ad875d0f860ebc631804116761b9c58d4041994e0ba404d804081130064000895f0b9e483c041862910ce02245288a3916960a541a98c0d140902262e7800112be138c2e98ad50b3a170451d84bd12be483c046895f181e02545f840198b9e28ec000895f0b9e483c2e98ad50b3a169c0448a51181e15b404a8bf11d7e00645ec8c370a32148c6aa8be68033173c2e98ad5097a363417389eb00322f2a04ac56d03621d0464d4089852a173c2e98ad50002257c271859d1ac62b5a041c5cf00bf2ab4019c03301a1000602f800101a101de25c84bd19d501866258b6680bf173c51d85cf159601842e785d315aa167403b808300be2ae48f6841f11c2271c0448a690f1a07b425e8ad68113173c8f68ab90b560b1c35682eb1586121c04482c1199e0a2407c86191e15022616385cf23da2ae42d582ff01f1017e02f8565010601dc03085cf0ba62b542ce85a71572107c04440918b9e2b5a046c2950ec61d8432687c28113219c3b7878d1ffa3f3c3a0834109e2073c8b58c1917562fc2041c0610bda17bc2ca85cf15722b0c53486ad138e03cc8f1407780ee173c2f58ad680ef018402f85cf0ba62b542ce80771572474c20f88e1138e003c6c680e10f1a150c25e85cb14a501de02f80d90b9e018e56b854f01a901862e78aac80bf017c2e78ad080bf173c52982950aae173c2e98ad50b3a2ae4556841f10662b5a028c9d7024d012e333805109ce36aa019c001010601dc04681c48003017c041807705da159404881cf0002026446481b90499000602f808300ee073c1678089078e1594176824b00c218ac2df84d1071e0ca40318be506be16b470383ab0746071c0e480cb036a04fc1418b81062e00047988f2b00960c9401981888123396c056805f0bba1df436186e31bda28f2038c8c906f20242030c08300ee017c03080ad0bba1df436185a70ba601c413c81cf03be35a451c86e314cd01862e985d500c214ec04a86170da902563158c7f00ed018603b82ed0c560c7c030838f01da020c03b85a70ba601c40e7805f061602b42ee877d0d861cbc04a81571b1a037c06e86e3160d037651c8a2f03c61ecc2228b8c812b02b465a808300ee169c04a8617015a17743be86c300be174c03881cf01be018430c838f01da0bb42b28249083a17040e280e30dc63bbc1ea896508120dcc221819313d9025604180770b4e174c038805f00c2319c804405f810601dc02f85ab0b4e174c65780710466334a038c5d5059e041c5c8405f810601dc17f862b05da159403091f91b52017c7598fad133606542d78b8105c203740ed818b00e2199203bc06101060c646c6814b00ee046c6398843012a02b465a82472446153c14e411b8106131418c8d8d00ee046a0a5c1cf00ee02b404183191b1a18ac0fa407781060c646c68076812b1754127407780ee18ac17f861f23f216fc173806105321fd203bc083059e01dc04185631b1a174c2d385d50296025427584f10a761b147c782c31345025604180770c562dbc0fd82e700c2073c2e089731086080404a41fb8ba6020c1af85a70baa) (ReplayFast.packedGroup 6 0x3a8c4c3817f1c450336052800516fe0b2a064c82b136d028e048844d089222a2048c091019202441b780a3000a0a3a051c44d08920162048c5cf0c5a041c12180f9012212c44af849902f9024608380f90c5a12d4052810701f2090c4af85cf0c5a024403180e28123257c226844900ae005c053810701f2045c1df812720ee203c40580a310c6004c0a88add0862029400585cf0aca03340868cd3057e061c00880911b6203c40f741178ace069a088cf15072a3c3a086c933126224bc086892c820f041c240847f0965041e5a78449089a23d2080ca6d14f210ec53d40f98c063282076c19b12be054c18284ac8153257c0054007800e02a2071c00702b5038600381ae81bb001c0e040d1800e233204fc007013d03360038a028197001c60040c7800e3a9a061c00711b103060038c44815f001c17d40ad800e07aa047c0070d6901e60038bf480c7001c6eb4049800e3eaa023c209154d009e23d800a8047148c093400b80662b0c023800a80370d2c093400b80162aea008c02d19562c2a005c377071e03b2003c5bf0b7a018c00880070036002c0138d4c8017004402480110742002a00dc01b0b7a008c0958456804716fc2de8c851a91006e00880230035009e691857b1a91008e00885bf0b7a008c0138e6d159a0044024c0071aa215f4693402787562eca011c023000e17fc2df86010b7a17f41d09025114a197c09383db08ae04cc6f080d1165e34a2011c5bf0b7a008c0138049011e00442df85bd0742350c7368acc804700441b980791cda008c6a68cf91a8e352421f84f91569008e03c85bd011e0e9c0118455026600440038d3319ee34bc6988d291a3e095c0c680c30301023e2ff85f50b7a12c422840798b7e16f4031c02700930eac29e40278022006e0038d4d0afa348a008c0070b7e18042fe801b0022009c01c81e10c7206f40808c0505f2047c09980ad00f20e8c1d48d4100c633e469e8d47019a012203cc079003617f430080270b7e078401c8639037a30140998d4880f3146400d85fd0c02009c2df81e1007218e40de8c05025a06ec00880330b42167c2de8acd155a3b0c28a8405073a023c03c8d73022e03cc031408f815a001c2fe85bf004e078430080390c7204042ff83db011e12ca056c01b0bfa180401385bf03c200e431c81bd180a04b40568010811f009c01c801b0c7206f42fe86010b7e0784602812d0bfe05cc0038101018a42fc80f85a50b4611c404780b504ee0b92047c01b0bfa180401385bf03c200e431c81bd180a04b42ff859f0bea36b43104079804e06ec2cf85a122921452013c0110066006c00385ff0b7e18042de85fd004e04cc1d3840d049a0f945b8885301c5009e03c8033004e0c8407480110036001c2df86010b7a17f46858d4907460ea46a08d3d16e2093412280c5081a0be41388d05023e33e40bf80cd0092351c32e808f0a1238ca03cc0070b02348a013c0330036009c031c13300f1009e00385ff0b7e18042de85fd081a009c12680ae8023001c30085fd17620a7c00d80630266004468540638066006c00385ff0b7e18042de85fd115223d46fa824d0cf2018c05740ad809e006c0948133000e18042fa85bd026a0b8c1c24079825a33d2034c1330819018e0968102804717fc2fa84b08037001c68f801b004616046984023875634aa00dc5bf0b7a338a008c5bf0b7a0382005c5bf0b42167c2de85111599002665f8a52800f002c00388bb000e16842cf80090022479c00b8f8a8013006c00385bf0b7a3d4c29c8d4311920de4004401b800e16fc2de801b0a720e1c06488c906f2015400b83890012350a00dc011000e16842cf85131cda032402a80170a9500460038bb28017001c2df85bd1909002609385ff0b7e17f41c88d3f06ce0db45a0803b07c1001e003801100d2006c03289092001001e00380090a3200cc2df86010b7a17f45568a3b15a22ae456b8063083e20fc6378a21153e022c005400980f2008c00480070b7e05b203cc023000e16842cf860100f203241d18c110a2d01e600383a300f205ec01183170012047c003812907560a1c047ccf91a0a345c69b8d4119ea0ad4060825f07d6064203cc033011e01e4088408f80460c5c003859f0bea141c30f4079804616fc2d0859f0b7a145c03c8b71050a15d203cc5a10b3e145c2b580070a3209e42ab87690b05008e01182670b7a16fc30085fd00f242bc0054023a13209ac2cf85a1000e16fc2de85350746145a004c5ff0c020d5c08185ff0c0217d42de85fd00120b0c04740098b7e16f40c14007800e02b401180ca800f008c063905f0192002400380cb8b7a0b0a063c5bd004603242df80c716e2037414782c3000d031e06e8023019202d47e080230bfe16fc2fa85bd1a1e342c56684550706371c73640238192032c01980f9071e16842cf86010bea046c0638d43043a0474574810709ea14543c3826d004606cc68d89650c42127469c8195078a340c6a282050d662daa08ec033018e0a0c07c811d03f215cc736411d806603e46a185ff0b42167c2fa85bd0a2a346456a850101f638946a8861b1a0e2b2a08dc0f90b7e16f45668e6d0ae616f42df8acd0b3e032c01980091d862ab41c785a50c0217d45748d5f12ca2bbc310849d01da29a40ca81b7022e04b45c240ad815a34c2088c5bd0b7e2b4207cc03301f2)) (q (ReplayFast.packedGroup 6 0x16ec03b80d90072055c8ca80d682af3c341cc415580ee055406c82eb0aca032c044803901f21f640ab8106808b022403b80d900720bac09e81351882011409f81470c2618443068be305c20b7c0fe820d0b620a4c2d780b5029201fc1d79149167e05dc5ce870101d2041c0e782af097a21fa022c135027a0bac0a5802d001601ac2d6833b0089055e2b685eb104206c20aac0d900e901162b280f719d20114278414b827a04d40a540c5876201d200cc019018a054c04dc09b0145054e2268004818b01bc00cc631090212c40748635018a0064063414d87fe053200cc019092e2172063c0190c620bbc18f828b018e00043f241238342048a0a8c32b0271053e20a8a32829b11641e1400b88e6002a0a5c4750015052623b800a828f1274005413f8936002a09ec149001504ee216800a826b11f4005412d88f2002a095c2e906d5000e00182b8825300342ef41118b6e262a019c111006628ca093c0f501a504862938126823b048402c411b9f0e02f208cc2e9041500ce01987cc822f00cc56840098066002206ac03301a9026e019809a822300cc08c410d80660612083c03315a9040601984d881fb00cc62140f9806625ea077c033199d03b6019898081d700cc41c40e380663022070c033184103760198bac81b700cc62c40d78066323a069c03317e103360198b24819300cc5cb40bf8066324a05ec033187102e60198c9c815f00cc46b40a38066271a04bc03313f1024e01989d8812300cc5bd408f80662ff2046c0331595020e0198b44810300cc587407d806629a203ac033153d01c60198b3a80bb00cc55c405b80662bc202cc0331441015e01989e080a700cc53e404b8066294a017c033005e1bac568403b80fa090201cc03301ad00b615d800a80570bac46e81be805303f46f940218906051447840198032103415983fd0c69007622480048033096c00c801d1076008401980ea8043007400c883b06ce18c412d811f0942087417781570616321429e8ea1012e1a6432988c90c6a36fc05c8075005609f4765401d8902034a00cc4810519005e17f8bde802b03bc34082c8802727ec00540118b761e32006c011092e12640068449089a014c009836f1611004e0068449089a23d401c80170bc63ecc00c801300b2015c02580a5002a085200cc00d089a00b2009c00d002e178c0068449089a23d401081270072015c4078b0b002600ec4234017801a112422688f5004200740088497024e00e44af86b11152016c0148057101e004c00b8019077e05bc56e88471056273a02dc00d0892113483b402980520e5c1c88dc51d9e08a40b04029822200a41ca8dbf04523b2a01dc01902dd0086006844d11d900760068011094e1134316801d014a1bec010801d001a112400884a7092e11344af80a501b6065c1e24021801a112400884a7089a00843028df4804300840068449089a23d47c74021803a0294316800d0022129c22686fa803b0034224801d0022129c24b8499089a257c05a8021010200ec02d822c807702041ee8ced225e3e72010c00d089a004425384970892257c476805701b6005c1e24011801a1134476800d089a112400880591152029c12a8576802300342268449024e00e431681e10042178c407801109621fa405f847f01050086006844d1ab2173c85b84490072257c31686b1030e47e457f8317131a015c01080150431008608181e1024e23d483b8add02aa27f449489d30216272a006c03b0042392c002800d028e058c4af899302a200e400585ed0c5a37ac3ff809316f23aa428c8005190226ac04c89b280770034316805d1bd600ec1b4405d9d520ea4006404f884a172404640358d0628fc53b8a27164229e2014cec7045236e2006c0711d52392c01c895f0b9e18b4250800d074623240488035023e2fdc589865f1fb62d740a7837b015e005c1508d531b3e37ac5bc907b1c06428483d80c91d7636647358e8f165200a409e4035805a3aa200cc95f0b9e059c5c4831b06c60542006c071001a013c1dc8126801b392c7548039000a00643418b4f0c9218b46f5848104b21214006895f00422c1404780350a32002c2f68967009e02445bc81370132192444685c2809f392c00282bf0c5a37ac5a7860709020964006895f00422c140478497007200d4725800502c6173c096804f16f20994076805c803318b46f58b4f09020964242800d12be0084582808f007200d4725800b0bda053c09d809116f204dc05180191fae320464d8a1081473aa428c8005001617b4640809904220402047c039006a028c83d813b011e049a051c039006a3aa403884a10772049c29880bc801b001401c8ca9169e12043168deb006a392c0b1807109422e2400680a316f2043c83d83b90179028e7258b4f001a001475481631712120401c862d1bd600d403884a101460e3c2988b79017b41ec05e40c9a0f62e1c4db40bd9d92367476683eb0179028e4af8b4f04b218b46f58b051c9600140b18b89090200e401a812701222de40474091825a203a047c9b915c226da038c0390b9e19ac7fb808f19ca2d3a037c1cd0ff500e604880a31c963aa428c895f0b9e18b425080391bd62d3c12c8ca9090212cc06e81e5029e04ec27284e91626049c4548379215201c4037811f025202940668b8101c2186c0b28add019230f41c883511b86) (ReplayFast.packedGroup 6 0x2e3148353000601dc014800b020e02242b28c3b133e04e2005c0a90762000c2f780290ada1f0c3ae88310eea015c2c38732800f002c046800300ee00a4008800f019a404c05483b10b7603b4003810c801f0044054862900ee000c0ff85bb0bde00a44188d2d07a213842f981150eba1ba417986cb001e3dd42a480af017a0ecc17b82751fd607543bb4011812202a403b80c90762000c163810100b618a42f7859d218a2fb4179800e8017002c046400f8ad615b401c861e801701dc00580770112000c0ff801901523ec46b886c705e61d7445c8107194a15ac7ba80748017006405480030052016c06680eb00763ec41d886c70d82007c3ae8fd7012615142cb845d090a2bfa003cd75090a0542001c00300fa01d4014800700160224025802f0bda02a420a808c8017257416182ff05ce0024007800a800f001c01480210012002c2fb807701520ec42f5808900a601742dd80111f0e10947bf874105e612143e18955020d0086144800700520b046908d1d0be61b2c044802d0095001e13c8cd301dd000e03e8077005202242dd802119a60a0c0198003020e16342d58095195d000e044800712ba334c14282ff000617ac01485d3007a00c41b8856b0aea1d740ca814717be07f47ba8048806701dc04485bb0bd600a43c780f50e3e023c7f480e28043001c044802900ee17ac01080650bd6001c0548032804301dc0108007011200a42f58065000e17ac019c4150065008600380890b7601dc2f580290042159408b806507620112032c0290092049a022cd810c52000430e80ed1b0900861748077005202b401083b1011216ec17485eb0f1e1cd4030856b0089018631480010c3a03b43cd402181a611fc010404981ae03cc04b404386ee28ca01ec62b0c3a15cc5be403b815215ac01e80190076041c8918ca5090a0bcc03b83b1052e35c415681ff0d822f84038403d81520f1c2b586290b760b1c03b83b10ada041c2e99123194a079c0a682f3051203bc5d08ef903fe020201dc56d00ed00e62e981068043022409680290bda0084017c59d0be61b2c016c09b2085008601084830053156403a402180be04d4014859d004217b462a4029890601d2010c481026a120c01080b9090e02fa010c5590bf21214000862105e6167424081350bda180c0048607004200a424380db14c20cdc5194029826a17b430180090c0e0374070833714e100862f685f30d961e343698021090e036c03080df0106087c7c3402181ba29c4038827f1139005e2fb8007005d003e318831f04f600ec063400b800e003a004c00705d6032c0074007802e0bfc00485670116120c03c860f001604f416c82d70f4a001c5d4806d0ce9002e6f48009802e0bfc014800b060e0c14179800900ee02241758021027a04d409f817500ca133a014c01700161864183830505fe002408b80770aa2022417584810152125c0a69003016a01fc431817505ae034401680391c1a04c41628db1005100e62408863025e115a016c4810c2612d2014c0d3033a035a005c9a5002e0bfc1798077011200241758021027a04d4005814b005a04ec035803d01ed008608b807501560ec42a885eb0b6e1dbc4598753082a03f444e857b1009005e010862b12ba334c1428be300522ba40a080170c86322a014c00101f50086004811700ee154402481fd041e010c11b8235004200e4014848500ce04dc09e866316ee035a033c2eb0092010c11b8235041e0084004811700ee12ec2a885b700ce03148db4067826a05d201cc04903fa083c0218237046a00841758009022e01dc2a880890b56174c16f8107027a00e4042402980ce1892010c0791bd20f7c0a280290041010e024809f1ace0bac241808b0ace083c5f18de900860b6c3a88001000d027e024820d03fa2f8c03b80890012045c1758067010a04f409a82df0b620a4c2d5800b0292187c09f8147075e17dc05a868b00fe1d8412681771f9e0aa2042c117097615442f585b7000203b431284850ede3dfc0698dcb017d019e004811700ee154425d804903fa15ac2db8ba68093002408b80770976154417582e105ba04dc09e85ab00921e9403385f70231019e310861f090a15ac352866301ad012617582dd0b560b8409e81370012045c03b84bb009217dc2b386210c3e12142b586a500e9012617580cb05ba16ac170813d02824264059826b047e1892022c3b10b7617ac5c9878f0f1a3f3c39a87410a8a3dd42cb859903fa3db41558137039e0b848338dae801315940048049026a00040aa91f8807315ac2dd89a100ed002600482eb008a05540338565011201dc01c80a701622ea4122824d03fa021404f81dd020d027e06c85650ba625b42ba899f20fa2e7201cc00905d6159404f80390499027e2b2804502aa002405080d905d6019c065808500fe02d40a08307243e043c1ad80f880730bac2b28009008a05540508daf041e036403380cb011201dc01c827906fa029408d82f305be027c0a285a70ba6050a08dc5bb0bd6046c44e80ab882a036a04fc0d90aca188431283df064e25b44cf809e814b0df4107800905d601140aa80670b5e0a8c16a82db028639dc4aa40a185d6032c05281f7060a0914095826b0b561892004c1cf00ee17ac04480390011019e2b28067014202ac10b9151051d0556175856502aa0d0424280cb0112))) (q (q (ReplayFast.packedGroup 6 0x3f3c00a89ab00722c8c5c985f30f4e04d46868a0b027a00aa01cc001004200a4640803f006e003c50c8a07002a26ac0618a0b131e1e9a01bc0190a3225e40014029912a00a2019c04f00f2014a014ca23000214640078a4b005200b601d83768053337c52640258b7600dc370916a804700242dd85f317f61b2c8b5806e800f003c028400180be001c09980008043016c000401980720002003c02d000100162a78377159100060078069000a28cc000805d0051000600280010032003c5528a33149620240288007158a048400d83bd00e22862003c4c5009201dc2b180d917b6008400381130cd607c4012402180ee3fec003400580020ddc023806080030064007806900460174000800500b2008402a801d0066245c05d4033808a010c471803300e6105402b4059801e00640118001000a01a402e80bb034a12943a2871900b2288c523890b14890166034805d01760694252874d0de201ec03e83a51fd601b471384151cd228ac0ce8a90805300a45524001801e008c000800580d22a94519805d0051000624280690046017400c80bb0002016403d807d00ca019c28c82f30ad6128c20a8005062601b40388a91126a28aa036ca15140e284c417818e800b001403880528047003c028800f00320ddc51985bb158e008c039807101010066007806900da003c00c8009001e107c1bb8a33149606ac4df406f97aa288a036c05d020601bc0368dee8103003c5308a19007a17bc001407f94861bb454e40358ab22a5a002c0050069000e04c800280fb0d54001407b8006001407f404d809a000a03bc16b000501d6002807a80e704a4001407193fe000a036c005033d01ae002868280d3392c0014067a2e2000a032d13500050186358800280bf3aa4001405d889e000a02dc5e100050166313800280af00145e64055800a29ba029c00514d9013e00289b28097001453d40498a56000a023c52f00050116002896e808700145a6403f800a0a2201ec00514e900ee29880028073178c0014037800a2832019c005178900c60028a54805b001415f4021800a29c200ec005144d00265228009145900560018295034645ac2f486c905e61d240734009800a000c0078015154a2a8407f85190a6214bc55382950b7617345548557097235f400481d303b22aac40b856d069222cc3ad8503084e105419c4015801e06a2004c5ed009d00160018005002a002431782ef0b522a440078398802b0074002800f002a29144dc807315410026002800f154a00bc0018009057a00c40378005154e155c00780150c5e030c0108a5b005a1e9a018c003000a00245538557148a0af405d800f154a0054317901314b6182c09189b9018600be20a8a90805b011c00a40298176292c6b68ab0800b0054002802901e20072014c5950b2640e400a401d8006002415e80ba800b000c00482bd002a001407880ba800b00742ad80291412000c2a6800500120af400a832f1646009c63e81088053000c2a69139002a153c2ac855700520cbc0138b2a805300545f780270f621c8436582b1039e30540018009057a00142f18be506c900760e8801480330ddc5584017804e0302006ca0b03ae298a004c00300121ac400283ab06ed0026001800d12ba298400a8009154a26fc07989a90d921c7c21b841f15610026001801705de18bc191801d007e002400182ef02a61d5a004c01d0012014200bc00305de18bc1918019050a002418e8005006e03944648055002e05e41a282d903e50066001862f05de0062004c00300120bbc043902d0c5e0c7419182692106422c58440098006021c00486b0803b000c31782ef004200661919083063a09a484590011611005e46483f4802b000c5178015002e2e3420f884f0032021c49c801d000a18bc2e78b5100523f1c81d872513ba1c641778fe901d200b483c89a7162e187c28680cf00d21d3c584402d800628bc00a8017171a107c00c808712722d440148fc70e56193c17982ff189a2d82014c0030032021c49c8a2f002a005c5a8810b0c5e173c5cd801d1466001424284a3162e38b458e83170b0238aa00bc003003200740a740158006001400a80170006054c5198377002b000c00a8a3900420c3c0148aeb097628bc571841f0c5e00740618adb105e19242f58ad90b9a0a6c7bc4029800600745178015061e00844178649010e24e431780c3147217ac0148b9f16c6107c0ff81e90be61e3439486dd0e821cf45dd82cd1ade2d6a014c003003a18bc00a80c31472289400185eb0c5e02743bd86dd0e82173c6cd81ac8043000c3178078803f000c0068042802b00645168003010e24e400e8a33145e26b451181a10029006600180191272054c02140198006001408f801788a6003e00680028013000c002862f120635e2003c0030ba214ac2f3832d166d000e044800f01aa16ec0018007000218ac6c68079022e01dc25d811d000e002403e4003802e000c05140178112017c007801181e6074407985930b2a40e2005c01b0015002600b8008800700441638009002e000a008c053011216ec007807d0bde1e3436980770022012c7ac80588023022400382f50095003e2a78076800f01d420a8006801704844b44007800e023403b800b022e2bd4001807501520ec42f78c9b11663f5c2b58060801718a4001802906a6002c06480492025) (ReplayFast.packedGroup 4 0x4c00585eb138a01e454e400b802600040088021004a002c03c802280171e344d889c10016011c4e18041137500963ba800105d2008c0388567138227144ca800b008e270a011c0010a32290c54c807f153a0a540058343008e10cc4198a9a80270004008851900460d34636834301d200944e280130606002c0238ad2802717b40094025843a3b1400780010a320d341a183c70e961e341818dd50d9e1b4c2c58025024a2c1a012ca4f008e002a011c00f082a2b1200bc00f0002008402a80170046009420a803c804b00440194017801e00f400a8001005a01aa00ac0290002008400a8017009e0094007803d003a1e9c0188073082a014a012c01d0be215640198024802f005400b80238a9e012a00bc0550022007200ac00f0052000400a8017146600ac011854f159100ae0078a3300e200d40154023804600de2f58ac8802f005464080290002008401b8071007226b41bb8047007628dc51a855702220ccc2f68017144900e600a8037005200048b58fcf00e200241bb803b0072155c2bf8ed1138100e60388c81004200643d3802317261644013804d0182298a01bc0010a320ddc20a8047007628ac54d8a991cd202da015ccbf004200642f685910bd6013409a8eb1159d00560078c810052000400c803f006e281c50c916b0d96)) (q (ReplayFast.packedGroup 3 0x155c51685191ab625a2001c0050002087401f8075003a320400c85191a4a000a002c001000e001401d8c88800b003c0028007802e320400a80010a32002c00380090026011c01d8105004217bc0068073002241ea010c0030f1a03d450e8a1b1ac210cc3cc4013801e320428c8377143200dc00140079902005c005800f002600bc01f8001003214640038047007600844bc8bfe8043000c50d8a1106062872009c01500022ee454b803b0271002e0078001001600ec028800b0aca000401080130bda3b140138062802701c4000800f0016004c01d85f30d960ddc5258b11137d004e01d81a88017002400080210022) (ReplayFast.packedGroup 1 0x1000a000c5038007146a00ec00f40079446003c5198a2d003a32042ab800700360d340238a2b146e01c42b389ad066628941748202800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27817 : (runProg 6 (evenMask 217) (s27817,get4 s27817 0) p27817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h68 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,Z5040,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R (R Z5474 u91 91) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),Z7089,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z288,(R (R Z4335 u91 91) u107 107),Z288,Z288⟩,⟨(R Z1203 u20 20),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2390 126),(R Z5694 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3439,Z7342,Z3439,Z3439⟩⟩,⟨⟨(R Z488 u106 106),Z4623,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u127 Z1588 127),(R Z5220 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2632,Z6271,Z2632,Z2632⟩,⟨Z3647,Z7661,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),(R Z4829 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1792,(R (R Z5354 u90 90) u107 107),Z1792,Z1792⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6924,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5071 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5557 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7154 u44 44),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4423,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2454,Z5741,Z2454,Z2454⟩,⟨Z3500,(R Z7466 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z547,Z4704,Z547,Z547⟩,⟨(R Z1657 u80 80),Z5262,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2671 56),(R Z6495 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3715,Z7722,Z3715,Z3715⟩⟩,⟨⟨Z771,(R Z4870 u107 107),Z771,Z771⟩,⟨(R u68 Z1853 68),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z3979 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4259 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1118,Z1118⟩,⟨Z2209,(R Z5611 u106 106),Z2209,Z2209⟩,⟨Z3325,Z7232,Z3325,Z3325⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4508,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2524 57),(R (R Z5775 u106 106) u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,(R Z7523 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z628,(R (R Z4756 u20 20) u84 84),Z628,Z628⟩,⟨Z1712,Z5290,Z1712,Z1712⟩,⟨Z2731,(R Z6638 u44 44),Z2731,Z2731⟩,⟨Z3757,Z7770,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4915 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R Z5410 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3018,Z7016,Z3018,Z3018⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5108 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2319 u46 46),Z5656,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,(R Z7298 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),(R Z4561 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1497 u125 125),(R Z5197 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2585,Z5830,Z2585,Z2585⟩,⟨Z3610,(R Z7589 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4782,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1751,(R Z5329 u90 90),Z1751,Z1751⟩,⟨(R u62 Z2792 62),(R Z6891 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3805⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4950 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R Z5447 u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3115,Z7059,Z3115,Z3115⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4164 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1047,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1047,Z1047⟩,⟨(R Z2024 u104 104),(R (R Z5479 u91 91) u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7103 u44 44),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z292,(R Z4352 u91 91),Z292,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5132 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2403,(R (R Z5708 u106 106) u107 107),Z2403,Z2403⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4636 u117 117),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1600 u91 91),Z5239,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2646,Z6370,Z2646,Z2646⟩,⟨Z3670,(R Z7691 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),(R Z4840 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5359 u90 90) u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u57 Z2938 57),(R Z6933 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4219 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z5573 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7182,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4432 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2486,(R (R Z5754 u106 106) u107 107),Z2486,Z2486⟩,⟨Z3517,(R Z7478 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u68 Z580 68),Z4734,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1672 1),(R Z5269 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2683 56),(R Z6538 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3722,(R Z7742 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z780,(R Z4899 u117 117),Z780,Z780⟩,⟨(R u68 Z1860 68),(R (R Z5384 u90 90) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2956 121),Z6980,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4267 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1126,Z1126⟩,⟨Z2285,(R Z5619 u107 107),Z2285,Z2285⟩,⟨Z3333,(R Z7255 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4520 u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1461,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R Z5790 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z7542 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z635,(R (R Z4760 u20 20) u84 84),Z635,Z635⟩,⟨Z1724,(R Z5303 u117 117),Z1724,Z1724⟩,⟨Z2743,(R Z6694 u44 44),Z2743,Z2743⟩,⟨Z3762,Z7786,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z854 65),(R Z4921 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1925 40),(R Z5425 u91 91),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3032 57),Z7024,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5113 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2332,Z5661,Z2332,Z2332⟩,⟨Z3412,(R (R Z7303 u44 44) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z440,(R Z4572 u106 106),Z440,Z440⟩,⟨(R u126 Z1535 126),(R Z5201 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2602,Z5855,Z2602,Z2602⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z683,(R (R Z4789 u90 90) u106 106),Z683,Z683⟩,⟨(R Z1760 u106 106),(R Z5340 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6895,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3827⟩,⟨⟨Z935,(R Z4960 u91 91),Z935,Z935⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5454 u91 91) u106 106),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3120,(R Z7064 u44 44),Z3120,Z3120⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1060,(R (R Z5062 u20 20) u84 84),Z1060,Z1060⟩,⟨(R u40 Z2041 40),(R (R Z5490 u91 91) u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u127 Z3245 127),(R Z7129 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z296,Z4379,Z296,Z296⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2425 u63 63),(R (R Z5721 u107 107) u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3455,(R (R Z7413 u28 28) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z515,(R Z4660 u117 117),Z515,Z515⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5247,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2660,(R Z6409 u28 28),Z2660,Z2660⟩,⟨Z3691,Z7706,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z742 71),Z4852,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1819 40),(R Z5365 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2942 57),(R Z6939 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5594 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),(R (R Z7198 u44 44) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4476 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5761 u106 106),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3524,(R Z7502 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z588,Z4745,Z588,Z588⟩,⟨(R u65 Z1694 65),(R Z5275 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2706,(R Z6562 u28 28),Z2706,Z2706⟩,⟨Z3737,(R (R Z7750 u28 28) u44 44),Z3737,Z3737⟩⟩,⟨⟨Z784,(R (R Z4907 u20 20) u84 84),Z784,Z784⟩,⟨Z1879,(R Z5391 u90 90),Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6993 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R Z4275 u90 90) u106 106),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5626,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3372,Z7270,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z395 1),(R Z4537 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1471 u30 30),(R (R Z5181 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,(R Z5800 u107 107),Z2560,Z2560⟩,⟨Z3579,(R Z7553 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z647,(R (R (R Z4764 u20 20) u84 84) u117 117),Z647,Z647⟩,⟨Z1732,(R (R Z5316 u90 90) u91 91),Z1732,Z1732⟩,⟨(R u62 Z2777 62),Z6710,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,(R Z7814 u44 44),Z3776,Z3776⟩⟩,⟨⟨Z869,(R Z4927 u106 106),Z869,Z869⟩,⟨(R Z1949 u46 46),(R Z5435 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z3046 121),Z7037,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4080⟩⟩,⟨⟨⟨Z265,(R Z4319 u91 91),Z265,Z265⟩,⟨(R u71 Z1171 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2342 u125 125),(R Z5670 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,(R Z7322 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z456,(R Z4584 u106 106),Z456,Z456⟩,⟨(R u126 Z1546 126),(R Z5206 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2611,(R Z6130 u28 28),Z2611,Z2611⟩,⟨Z3619,(R Z7619 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R Z700 u80 80),(R Z4802 u91 91),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1764 u106 106),(R Z5344 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2831 56),Z6900,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3835⟩,⟨⟨Z956,Z4979,Z956,Z956⟩,⟨(R u7 Z1990 7),(R Z5462 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3181 62),(R Z7073 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4191 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u117 117),(R (R Z5066 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R (R Z5504 u91 91) u117 117),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u127 Z3256 127),(R Z7135 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4391,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),(R (R Z5142 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u127 Z2437 127),Z5730,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3470,(R Z7438 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R Z4679 u117 117),(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,⟨Z1650,(R Z5254 u117 117),Z1650,Z1650⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3708,(R Z7714 u44 44),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z749 71),(R Z4860 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1846,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1846,Z1846⟩,⟨(R u57 Z2946 57),Z6951,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4245,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1108,Z1108⟩,⟨(R Z2161 u46 46),Z5606,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3320,(R Z7217 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z336 7),Z4491,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),(R Z5769 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z7512 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z609,(R (R (R Z4752 u20 20) u84 84) u90 90),Z609,Z609⟩,⟨(R u65 Z1701 65),(R (R Z5281 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2716 u84 84),Z6594,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3750,(R Z7757 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,(R Z5401 u90 90),Z1898,Z1898⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7009,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4023⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z4281 u90 90),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5104 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z5636,Z2295,Z2295⟩,⟨Z3378,(R Z7289 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,(R (R Z5193 u90 90) u91 91),Z1487,Z1487⟩,⟨Z2570,(R (R Z5812 u107 107) u117 117),Z2570,Z2570⟩,⟨Z3594,(R Z7574 u44 44),Z3594,Z3594⟩⟩,⟨⟨Z653,(R Z4774 u106 106),Z653,Z653⟩,⟨Z1739,(R (R Z5320 u90 90) u91 91),Z1739,Z1739⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6887,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3783,(R Z7837 u44 44),Z3783,Z3783⟩⟩,⟨⟨Z884,Z4935,Z884,Z884⟩,⟨Z1969,(R Z5441 u91 91),Z1969,Z1969⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7049 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨Z270,(R Z4325 u91 91),Z270,Z270⟩,⟨Z1182,(R (R Z5122 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u126 Z2377 126),Z5685,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7334,Z3428,Z3428⟩⟩,⟨⟨Z462,(R Z4596 u107 107),Z462,Z462⟩,⟨Z1574,(R (R Z5213 u91 91) u107 107),Z1574,Z1574⟩,⟨Z2619,(R Z6218 u44 44),Z2619,Z2619⟩,⟨Z3635,Z7637,Z3635,Z3635⟩⟩,⟨⟨(R Z704 u80 80),(R Z4806 u91 91),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1782,(R (R Z5348 u90 90) u117 117),Z1782,Z1782⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6919,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3854⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5010,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1996 7),(R (R Z5467 u91 91) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3202 126),(R (R Z7078 u44 44) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4143 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4152 u20 20) u84 84) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1041,(R Z5043 u117 117),Z1041,Z1041⟩,⟨(R u71 Z2021 71),(R (R Z5475 u91 91) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),(R Z7091 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z289,(R (R Z4336 u91 91) u107 107),Z289,Z289⟩,⟨Z1210,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1210,Z1210⟩,⟨(R u126 Z2394 126),Z5696,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,Z7347,Z3441,Z3441⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4624,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u127 Z1589 127),Z5236,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2634,Z6286,Z2634,Z2634⟩,⟨Z3651,Z7667,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z714 7),Z4830,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,(R Z5355 u90 90),Z1797,Z1797⟩,⟨(R (R u56 Z2900 56) u64 64),Z6925,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1082,Z1082⟩,⟨(R u57 Z2091 57),Z5560,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7159 u44 44),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4425,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u40 Z2463 40),(R Z5743 u117 117),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3501,(R (R Z7470 u44 44) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4715 u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1658 u80 80),(R Z5264 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2672 56),(R Z6518 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3716,(R Z7728 u44 44),Z3716,Z3716⟩⟩,⟨⟨Z774,Z4877,Z774,Z774⟩,⟨(R u68 Z1854 68),(R (R Z5380 u90 90) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2952 121),Z6965,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4260 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1123,Z1123⟩,⟨(R Z2210 u44 44),(R (R Z5613 u106 106) u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,Z7242,Z3326,Z3326⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4515 u106 106),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5170 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2525 57),(R Z5777 u106 106),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,(R Z7525 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z629,(R (R Z4757 u20 20) u84 84),Z629,Z629⟩,⟨Z1717,(R Z5294 u117 117),Z1717,Z1717⟩,⟨Z2735,Z6646,Z2735,Z2735⟩,⟨Z3758,Z7776,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4916 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),(R (R Z5413 u90 90) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3020 57),(R Z7018 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2320 u46 46),Z5657,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z7299 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z428 65),(R Z4563 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u125 125),(R (R Z5198 u90 90) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2586,(R Z5833 u117 117),Z2586,Z2586⟩,⟨Z3611,(R Z7590 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4784 u90 90) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1754,(R Z5334 u90 90),Z1754,Z1754⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3806⟩,⟨⟨(R Z913 u84 84),(R Z4953 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1975,(R Z5448 u91 91),Z1975,Z1975⟩,⟨Z3117,Z7060,Z3117,Z3117⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4168 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,(R (R Z5059 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u40 Z2032 40),(R Z5481 u91 91),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z3242 127),Z7107,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z293,(R (R Z4356 u91 91) u117 117),Z293,Z293⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5133 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2405,(R Z5710 u106 106),Z2405,Z2405⟩,⟨Z3447,(R Z7379 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z503,Z4644,Z503,Z503⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨Z2647,(R Z6386 u44 44),Z2647,Z2647⟩,⟨Z3677,(R Z7694 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z722 7),Z4841,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5361 u90 90),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u57 Z2939 57),(R Z6934 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2102 57),(R Z5582 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7191 u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4435 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2501 u104 104),(R (R Z5755 u106 106) u107 107),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3519,(R (R Z7484 u44 44) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u68 Z581 68),(R Z4736 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1680,(R Z5270 u106 106),Z1680,Z1680⟩,⟨Z2694,(R (R Z6554 u28 28) u44 44),Z2694,Z2694⟩,⟨Z3724,(R (R Z7744 u28 28) u44 44),Z3724,Z3724⟩⟩,⟨⟨Z781,(R (R Z4904 u20 20) u84 84),Z781,Z781⟩,⟨(R u68 Z1864 68),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2957 121),(R Z6982 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4268 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1127,Z1127⟩,⟨Z2286,(R (R Z5621 u107 107) u117 117),Z2286,Z2286⟩,⟨Z3335,Z7259,Z3335,Z3335⟩⟩,⟨⟨Z387,Z4523,Z387,Z387⟩,⟨Z1464,(R (R Z5176 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u121 Z2547 121),(R (R Z5792 u107 107) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z7544,Z3570,Z3570⟩⟩,⟨⟨Z637,(R (R Z4761 u20 20) u84 84),Z637,Z637⟩,⟨Z1726,(R Z5308 u117 117),Z1726,Z1726⟩,⟨Z2744,(R Z6695 u44 44),Z2744,Z2744⟩,⟨Z3763,(R Z7792 u44 44),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z856 65),(R Z4922 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1928 40),(R Z5429 u91 91),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3033 57),Z7025,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5115 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2334,(R (R Z5663 u106 106) u107 107),Z2334,Z2334⟩,⟨Z3413,Z7312,Z3413,Z3413⟩⟩,⟨⟨Z450,(R (R Z4575 u106 106) u117 117),Z450,Z450⟩,⟨(R u126 Z1536 126),(R Z5202 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2607,(R Z5858 u117 117),Z2607,Z2607⟩,⟨Z3616,(R Z7595 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z686,(R Z4793 u90 90),Z686,Z686⟩,⟨Z1761,(R Z5341 u90 90),Z1761,Z1761⟩,⟨Z2825,(R Z6897 u44 44),Z2825,Z2825⟩,Z3829⟩,⟨⟨(R Z938 u20 20),(R Z4964 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5456 u91 91),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7069 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1070,Z1070⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5492 u91 91),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u127 Z3247 127),(R Z7130 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z298,(R Z4383 u106 106),Z298,Z298⟩,⟨Z1235,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1235,Z1235⟩,⟨(R Z2426 u63 63),(R Z5723 u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3456,(R Z7417 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z519,Z4665,Z519,Z519⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5248 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2661,(R Z6410 u28 28),Z2661,Z2661⟩,⟨Z3692,(R Z7708 u44 44),Z3692,Z3692⟩⟩,⟨⟨(R u71 Z745 71),Z4853,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R Z5366 u90 90),Z1821,Z1821⟩,⟨(R u57 Z2943 57),(R Z6940 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4228,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1103,Z1103⟩,⟨Z2145,Z5596,Z2145,Z2145⟩,⟨Z3317,(R Z7200 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z332 71),(R Z4480 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1353,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1353,Z1353⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5762 u106 106),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3525,Z7504,Z3525,Z3525⟩⟩,⟨⟨(R u68 Z592 68),(R Z4747 u117 117),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1695 65),(R Z5277 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2713 u120 120),(R Z6566 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3738,(R Z7752 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z811,(R (R Z4908 u20 20) u84 84),Z811,Z811⟩,⟨Z1885,(R (R Z5393 u90 90) u117 117),Z1885,Z1885⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6995 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4016 u107 107)⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R (R Z4276 u90 90) u106 106),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u7 Z1135 7),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z5628 u117 117),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3373,(R Z7274 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R Z4539 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2563,(R (R Z5803 u107 107) u117 117),Z2563,Z2563⟩,⟨Z3589,(R Z7562 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z649,(R (R Z4766 u20 20) u84 84),Z649,Z649⟩,⟨Z1734,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1734,Z1734⟩,⟨(R u62 Z2780 62),Z6884,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3778,Z7820,Z3778,Z3778⟩⟩,⟨⟨Z873,(R Z4928 u107 107),Z873,Z873⟩,⟨Z1957,(R Z5436 u91 91),Z1957,Z1957⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7038 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨Z267,(R Z4320 u91 91),Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z5119 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2344 u125 125),(R Z5672 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,Z7326,Z3424,Z3424⟩⟩,⟨⟨Z459,(R Z4591 u107 107),Z459,Z459⟩,⟨Z1553,(R Z5209 u91 91),Z1553,Z1553⟩,⟨Z2612,(R Z6131 u28 28),Z2612,Z2612⟩,⟨Z3620,Z7621,Z3620,Z3620⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4803 u91 91) u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1765,(R Z5345 u90 90),Z1765,Z1765⟩,⟨(R u127 Z2868 127),Z6901,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3837⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z4982 u107 107),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1992 7),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7074 u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4192 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u117 117),(R (R Z5067 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 Z2052 40),(R Z5538 u117 117),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u127 Z3257 127),(R Z7136 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4399,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R (R Z5143 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2441 127),(R Z5734 u117 117),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3471,(R (R Z7447 u28 28) u80 80),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z544 u67 67) u91 91) u107 107),Z4687,(R (R (R Z544 u67 67) u91 91) u107 107),(R (R (R Z544 u67 67) u91 91) u107 107)⟩,⟨(R Z1653 u80 80),Z5256,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2667 56),Z6486,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3710,Z7716,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z751 71),(R Z4862 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1847,(R (R Z5374 u90 90) u106 106),Z1847,Z1847⟩,⟨(R u57 Z2947 57),Z6953,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4248,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1112,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1112,Z1112⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5608 u106 106) u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3321,Z7221,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z337 7),Z4496,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1367,(R (R Z5165 u20 20) u84 84),Z1367,Z1367⟩,⟨(R u57 Z2512 57),(R (R Z5770 u106 106) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z7514,Z3545,Z3545⟩⟩,⟨⟨Z620,(R (R (R Z4753 u20 20) u84 84) u91 91),Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z5283 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6595,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3753,(R (R Z7764 u28 28) u44 44),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z5403 u90 90),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7010,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨Z194,(R Z4283 u90 90),Z194,Z194⟩,⟨(R u7 Z1143 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z5638,Z2310,Z2310⟩,⟨Z3380,(R Z7294 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4555 u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1490,(R Z5194 u90 90),Z1490,Z1490⟩,⟨Z2576,(R Z5819 u117 117),Z2576,Z2576⟩,⟨Z3595,(R Z7578 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z654,(R Z4775 u107 107),Z654,Z654⟩,⟨Z1741,(R (R Z5321 u90 90) u91 91),Z1741,Z1741⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6888,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3786,(R Z7838 u44 44),Z3786,Z3786⟩⟩,⟨⟨Z897,(R (R Z4937 u90 90) u91 91),Z897,Z897⟩,⟨(R Z1971 u104 104),(R Z5443 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7055,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4091⟩⟩,⟨⟨⟨Z271,(R Z4327 u91 91),Z271,Z271⟩,⟨Z1184,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1184,Z1184⟩,⟨(R u126 Z2382 126),Z5688,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,Z7336,Z3430,Z3430⟩⟩,⟨⟨Z467,(R Z4599 u107 107),Z467,Z467⟩,⟨(R Z1577 u63 63),(R Z5214 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2620,Z6226,Z2620,Z2620⟩,⟨Z3641,Z7641,Z3641,Z3641⟩⟩,⟨⟨Z705,(R (R Z4809 u91 91) u117 117),Z705,Z705⟩,⟨Z1787,(R Z5350 u90 90),Z1787,Z1787⟩,⟨(R u56 Z2885 56),Z6920,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3858⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z5015 u106 106),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u7 Z1997 7),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),Z7083,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,(R Z5052 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R (R Z5476 u91 91) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z7097 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z290,(R Z4339 u91 91),Z290,Z290⟩,⟨Z1222,(R (R Z5130 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2401,Z5700,Z2401,Z2401⟩,⟨Z3443,(R Z7356 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4627,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u127 Z1594 127),(R Z5237 u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2644,(R (R Z6334 u44 44) u80 80),Z2644,Z2644⟩,⟨Z3661,(R Z7674 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),Z4838,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5356 u90 90),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u57 Z2935 57),Z6926,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3863⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4215 u106 106),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1083,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1083,Z1083⟩,⟨(R u57 Z2095 57),(R Z5562 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7173 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4427,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5745,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3503,(R (R Z7475 u44 44) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4716 u117 117),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R u1 Z1663 1),Z5266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2677 56),(R Z6519 u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3718,(R Z7729 u44 44),Z3718,Z3718⟩⟩,⟨⟨Z777,(R Z4879 u117 117),Z777,Z777⟩,⟨Z1858,(R (R Z5382 u90 90) u107 107),Z1858,Z1858⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4263 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1124,Z1124⟩,⟨(R Z2212 u44 44),(R Z5615 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3327,(R Z7244 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4516 u106 106),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5172 u20 20) u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u121 Z2535 121),(R (R Z5784 u106 106) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z7533,Z3566,Z3566⟩⟩,⟨⟨Z631,(R (R (R Z4758 u20 20) u84 84) u106 106),Z631,Z631⟩,⟨Z1720,Z5296,Z1720,Z1720⟩,⟨Z2740,Z6666,Z2740,Z2740⟩,⟨Z3759,(R Z7783 u44 44),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u117 117),(R Z5418 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3021 57),Z7020,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4300 u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5110 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2323,Z5658,Z2323,Z2323⟩,⟨Z3388,(R Z7300 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z430 65),(R Z4564 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1499 u125 125),(R (R Z5199 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2590,(R Z5843 u117 117),Z2590,Z2590⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4786 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1757,(R (R Z5336 u90 90) u117 117),Z1757,Z1757⟩,⟨(R u126 Z2816 126),Z6893,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3823⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4956 u91 91) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1976 u104 104),(R (R Z5450 u91 91) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3118,Z7061,Z3118,Z3118⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4171 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,(R (R Z5060 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u56 (R u40 Z2033 40) 56),(R (R Z5484 u91 91) u117 117),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u127 Z3243 127),Z7112,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z294,(R Z4364 u91 91),Z294,Z294⟩,⟨(R Z1232 u120 120),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2412,(R (R Z5713 u106 106) u117 117),Z2412,Z2412⟩,⟨Z3451,(R Z7384 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z509,Z4651,Z509,Z509⟩,⟨Z1614,(R Z5243 u117 117),Z1614,Z1614⟩,⟨Z2649,(R Z6387 u44 44),Z2649,Z2649⟩,⟨Z3689,Z7699,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z723 7),Z4843,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5363 u90 90) u106 106),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u57 Z2940 57),(R Z6937 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4223,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2126 121),Z5587,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R (R Z7192 u28 28) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4447,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3521,(R Z7491 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u68 Z586 68),Z4740,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),(R Z5272 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2695,(R (R Z6555 u28 28) u44 44),Z2695,Z2695⟩,⟨Z3733,(R Z7746 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z782,(R (R (R Z4905 u20 20) u84 84) u90 90),Z782,Z782⟩,⟨(R Z1865 u104 104),(R (R Z5388 u90 90) u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2961 121),Z6986,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4271 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1128,Z1128⟩,⟨Z2287,(R Z5623 u107 107),Z2287,Z2287⟩,⟨Z3337,Z7265,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),Z4524,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),(R (R Z5178 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2548 121),(R Z5794 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z7548 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z641,(R (R Z4762 u20 20) u84 84),Z641,Z641⟩,⟨Z1729,(R (R Z5314 u90 90) u91 91),Z1729,Z1729⟩,⟨Z2772,(R Z6698 u44 44),Z2772,Z2772⟩,⟨Z3764,(R Z7799 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z859,Z4923,Z859,Z859⟩,⟨Z1931,(R Z5432 u91 91),Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7026,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4076⟩⟩,⟨⟨⟨Z247,(R Z4315 u91 91),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R Z5116 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,(R Z5664 u106 106),Z2336,Z2336⟩,⟨Z3415,Z7314,Z3415,Z3415⟩⟩,⟨⟨Z452,(R (R Z4576 u106 106) u117 117),Z452,Z452⟩,⟨(R u126 Z1541 126),(R Z5203 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2608,Z6046,Z2608,Z2608⟩,⟨Z3617,(R Z7596 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z687,(R Z4797 u90 90),Z687,Z687⟩,⟨(R Z1762 u106 106),(R (R Z5342 u90 90) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2826 56),Z6898,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3830⟩,⟨⟨(R Z940 u20 20),(R Z4970 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5457 u91 91),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7070 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4183 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5495 u91 91) u117 117),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u127 Z3254 127),(R Z7131 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4384 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),(R (R Z5140 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u127 Z2430 127),Z5726,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3458,(R (R Z7419 u44 44) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z4667,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5249 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2663,(R Z6411 u28 28),Z2663,Z2663⟩,⟨Z3696,Z7710,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z746 71),(R Z4855 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1824 40),(R (R Z5369 u90 90) u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z2944 57),(R (R Z6942 u44 44) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4231,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1105,Z1105⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5599 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3318,Z7209,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4483,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1358,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1358,Z1358⟩,⟨(R (R Z2506 u80 80) u104 104),(R (R Z5764 u106 106) u117 117),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3530,Z7506,Z3530,Z3530⟩⟩,⟨⟨(R Z595 u80 80),Z4749,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5278 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6578,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3739,(R (R Z7755 u28 28) u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4909 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z5395 u90 90),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4019⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4279 u90 90) u107 107),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5102 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2291 u106 106) u107 107),Z5630,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3375,Z7276,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z402 1),(R Z4540 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1484,(R (R Z5185 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2566,(R Z5805 u107 107),Z2566,Z2566⟩,⟨Z3591,(R Z7568 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z651,(R Z4768 u90 90),Z651,Z651⟩,⟨Z1735,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1735,Z1735⟩,⟨(R u62 Z2781 62),Z6885,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,Z7822,Z3780,Z3780⟩⟩,⟨⟨Z881,Z4932,Z881,Z881⟩,⟨Z1959,(R Z5437 u91 91),Z1959,Z1959⟩,⟨Z3071,Z7041,Z3071,Z3071⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨Z268,(R Z4321 u91 91),Z268,Z268⟩,⟨(R u71 Z1174 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2345 u125 125),Z5681,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z7332,Z3425,Z3425⟩⟩,⟨⟨Z460,(R Z4592 u107 107),Z460,Z460⟩,⟨Z1554,(R Z5210 u91 91),Z1554,Z1554⟩,⟨Z2613,(R Z6154 u44 44),Z2613,Z2613⟩,⟨Z3627,(R Z7628 u44 44),Z3627,Z3627⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4804 u91 91) u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1773,(R Z5346 u90 90),Z1773,Z1773⟩,⟨(R u127 Z2869 127),Z6911,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3839⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4991,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5465 u91 91) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),(R Z7075 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4196 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R Z5068 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2083,(R (R Z5547 u106 106) u117 117),Z2083,Z2083⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7139,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4408 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u127 Z2443 127),Z5736,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3472,(R (R Z7451 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4688,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1655 u80 80),(R Z5258 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2668,(R Z6493 u28 28),Z2668,Z2668⟩,⟨Z3712,(R Z7719 u44 44),Z3712,Z3712⟩⟩,⟨⟨Z768,(R (R Z4864 u106 106) u117 117),Z768,Z768⟩,⟨(R u68 Z1848 68),(R (R Z5375 u90 90) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2948 57),(R Z6955 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4255 u90 90) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1114,Z1114⟩,⟨Z2204,(R Z5609 u106 106),Z2204,Z2204⟩,⟨Z3322,(R Z7223 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4505,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1439,(R (R Z5166 u20 20) u84 84),Z1439,Z1439⟩,⟨(R u57 Z2518 57),(R Z5772 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7516,Z3546,Z3546⟩⟩,⟨⟨Z621,(R (R Z4754 u20 20) u84 84),Z621,Z621⟩,⟨(R u65 Z1704 65),Z5285,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6614 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3754,(R Z7766 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4913 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R (R Z5404 u90 90) u117 117),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7012 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2316 u46 46),(R Z5639 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,(R Z7295 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4556 u106 106) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u125 125),(R Z5195 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2581,Z5821,Z2581,Z2581⟩,⟨Z3596,Z7582,Z3596,Z3596⟩⟩,⟨⟨Z657,Z4776,Z657,Z657⟩,⟨Z1744,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1744,Z1744⟩,⟨(R u62 Z2789 62),Z6889,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3801,(R Z7839 u44 44),Z3801,Z3801⟩⟩,⟨⟨Z909,(R Z4941 u90 90),Z909,Z909⟩,⟨(R Z1972 u104 104),(R (R Z5444 u91 91) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7056,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,Z4095⟩⟩,⟨⟨⟨Z284,(R (R Z4331 u91 91) u106 106),Z284,Z284⟩,⟨(R u56 Z1191 56),(R (R Z5125 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 Z2384 126),Z5691,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3433,Z7337,Z3433,Z3433⟩⟩,⟨⟨Z477,(R (R Z4608 u107 107) u117 117),Z477,Z477⟩,⟨(R Z1578 u63 63),(R Z5215 u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2623,Z6245,Z2623,Z2623⟩,⟨Z3642,(R Z7646 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),Z4827,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5352 u90 90),Z1788,Z1788⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6922 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,Z3859⟩,⟨⟨Z1023,(R (R Z5017 u106 106) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R Z5471 u91 91) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z7084,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4160 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),Z7101,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z291,(R Z4343 u91 91),Z291,Z291⟩,⟨(R Z1229 u84 84),(R (R Z5131 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2402,(R Z5703 u117 117),Z2402,Z2402⟩,⟨Z3445,(R Z7359 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4635 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u127 Z1595 127),(R Z5238 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2645,(R Z6342 u80 80),Z2645,Z2645⟩,⟨Z3663,(R Z7683 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R Z4839 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1814 u67 67),(R Z5357 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u57 Z2936 57),(R Z6928 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3864⟩⟩,⟨⟨⟨Z35,(R Z4216 u106 106),Z35,Z35⟩,⟨Z1086,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1086,Z1086⟩,⟨(R u57 Z2099 57),(R Z5568 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7178 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4431 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1296,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1296,Z1296⟩,⟨Z2481,(R Z5748 u117 117),Z2481,Z2481⟩,⟨Z3505,(R Z7476 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4733 u20 20) u84 84),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1666 1),(R (R Z5268 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2678 56),Z6526,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3719,(R Z7735 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z779,(R Z4890 u117 117),Z779,Z779⟩,⟨(R u68 Z1859 68),(R (R Z5383 u90 90) u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4264 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1125,Z1125⟩,⟨(R Z2213 u44 44),(R Z5617 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3328,(R Z7251 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z363 71),(R Z4519 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R (R Z5173 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R Z5789 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z7539,Z3568,Z3568⟩⟩,⟨⟨Z632,(R (R (R Z4759 u20 20) u84 84) u107 107),Z632,Z632⟩,⟨Z1723,(R Z5299 u117 117),Z1723,Z1723⟩,⟨Z2741,(R Z6690 u44 44),Z2741,Z2741⟩,⟨Z3760,Z7785,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4919 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z5422 u91 91) u107 107),Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z7023 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4305 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2325,(R Z5659 u117 117),Z2325,Z2325⟩,⟨Z3390,(R Z7301 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),(R Z4567 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1530 126),(R Z5200 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2596,(R Z5848 u117 117),Z2596,Z2596⟩,⟨Z3614,(R (R Z7593 u28 28) u44 44),Z3614,Z3614⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4788 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1759 u106 106),(R Z5338 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2818 126),Z6894,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3826⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4958 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R Z5452 u91 91),Z1977,Z1977⟩,⟨Z3119,Z7062,Z3119,Z3119⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4172 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,(R (R Z5061 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5486 u91 91),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u127 Z3244 127),Z7122,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z295,Z4375,Z295,Z295⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5136 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2423,(R Z5715 u106 106),Z2423,Z2423⟩,⟨Z3454,(R Z7403 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z514,(R Z4659 u117 117),Z514,Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5245,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6394,Z2658,Z2658⟩,⟨Z3690,Z7705,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z725 7),(R Z4849 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R (R Z5364 u90 90) u107 107),Z1818,Z1818⟩,⟨(R u57 Z2941 57),(R Z6938 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5588 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),(R Z7196 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4455 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2503 u80 80),(R (R Z5759 u106 106) u107 107),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3522,Z7495,Z3522,Z3522⟩⟩,⟨⟨(R u68 Z587 68),(R Z4741 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1692 65),(R (R Z5273 u106 106) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,(R Z6558 u28 28),Z2700,Z2700⟩,⟨Z3735,(R Z7748 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z783,(R (R (R Z4906 u20 20) u84 84) u91 91),Z783,Z783⟩,⟨Z1871,(R Z5390 u90 90),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6990,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4272 u90 90),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1129,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1129,Z1129⟩,⟨Z2288,Z5625,Z2288,Z2288⟩,⟨Z3339,(R Z7268 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),Z4531,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2556 u117 117),(R (R Z5798 u107 107) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3574,Z7550,Z3574,Z3574⟩⟩,⟨⟨Z646,(R (R Z4763 u20 20) u84 84),Z646,Z646⟩,⟨Z1730,(R (R Z5315 u90 90) u91 91),Z1730,Z1730⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6702,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3775,(R Z7804 u44 44),Z3775,Z3775⟩⟩,⟨⟨Z864,Z4926,Z864,Z864⟩,⟨(R u40 Z1937 40),(R (R Z5433 u91 91) u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7032 u44 44),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4079⟩⟩,⟨⟨⟨Z262,(R Z4316 u91 91),Z262,Z262⟩,⟨(R u71 Z1169 71),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2339,(R (R Z5668 u106 106) u117 117),Z2339,Z2339⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩,⟨⟨Z453,(R Z4583 u106 106),Z453,Z453⟩,⟨(R u126 Z1542 126),(R (R Z5204 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2610,Z6114,Z2610,Z2610⟩,⟨Z3618,Z7599,Z3618,Z3618⟩⟩,⟨⟨(R Z699 u80 80),(R Z4800 u91 91),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1763 u106 106),(R (R Z5343 u90 90) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2829 56),Z6899,(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3833⟩,⟨⟨Z943,(R Z4975 u117 117),Z943,Z943⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5460 u91 91) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7072 u28 28) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4184 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u117 117),(R (R Z5065 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5497 u91 91),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u127 Z3255 127),(R Z7134 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4387 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R (R Z5141 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u127 Z2435 127),(R Z5728 u117 117),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3469,(R Z7428 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z4668,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z1637,Z5250,Z1637,Z1637⟩,⟨Z2665,(R Z6434 u44 44),Z2665,Z2665⟩,⟨Z3707,Z7712,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4859 u106 106) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 Z1830 40),(R Z5371 u90 90),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z2945 57),(R Z6949 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4240 u117 117),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1106,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1106,Z1106⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5604 u117 117),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3319,(R Z7211 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z334,Z4489,Z334,Z334⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,(R Z5766 u106 106),Z2507,Z2507⟩,⟨Z3531,Z7510,Z3531,Z3531⟩⟩,⟨⟨Z599,(R (R Z4751 u20 20) u84 84),Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5279 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6586 u44 44),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3741,(R Z7756 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4910 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R (R Z5399 u90 90) u117 117),Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7003,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4020⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R Z4280 u90 90) u107 107),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5103 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2292 u106 106) u107 107),(R Z5634 u117 117),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3376,(R Z7288 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),Z4545,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1485,Z1485⟩,⟨Z2567,(R (R Z5807 u107 107) u117 117),Z2567,Z2567⟩,⟨Z3593,Z7572,Z3593,Z3593⟩⟩,⟨⟨Z652,Z4773,Z652,Z652⟩,⟨Z1736,(R (R Z5319 u90 90) u91 91),Z1736,Z1736⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6886 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3782,(R Z7828 u44 44),Z3782,Z3782⟩⟩,⟨⟨Z882,(R Z4933 u117 117),Z882,Z882⟩,⟨Z1960,(R (R Z5439 u91 91) u117 117),Z1960,Z1960⟩,⟨(R (R Z3092 u44 44) u64 64),Z7047,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨Z269,(R Z4323 u91 91),Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z5121 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2346 u125 125),(R Z5683 u117 117),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7333 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z461,(R Z4595 u107 107),Z461,Z461⟩,⟨Z1555,(R Z5211 u91 91),Z1555,Z1555⟩,⟨Z2617,(R Z6194 u28 28),Z2617,Z2617⟩,⟨Z3632,(R Z7633 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z703,(R Z4805 u91 91),Z703,Z703⟩,⟨Z1777,(R Z5347 u90 90),Z1777,Z1777⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6913 u44 44),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3840⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5002 u106 106),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1995 7),(R (R Z5466 u91 91) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),(R Z7076 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R (R Z5555 u107 107) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7146,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4415,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1251 57),(R (R Z5146 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2449 u107 107),(R Z5739 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3475,(R Z7455 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z546,Z4701,Z546,Z546⟩,⟨(R Z1656 u80 80),Z5261,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2669,(R Z6494 u28 28),Z2669,Z2669⟩,⟨Z3713,Z7720,Z3713,Z3713⟩⟩,⟨⟨Z770,(R Z4866 u106 106),Z770,Z770⟩,⟨Z1852,(R (R Z5376 u90 90) u106 106),Z1852,Z1852⟩,⟨(R u121 Z2949 121),Z6957,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4256 u90 90) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1116,Z1116⟩,⟨Z2207,(R Z5610 u106 106),Z2207,Z2207⟩,⟨Z3323,(R Z7228 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z342 7),Z4507,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5167 u20 20) u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2521 57),(R Z5774 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,Z7520,Z3547,Z3547⟩⟩,⟨⟨Z623,(R (R Z4755 u20 20) u84 84),Z623,Z623⟩,⟨Z1706,(R Z5288 u117 117),Z1706,Z1706⟩,⟨Z2722,Z6622,Z2722,Z2722⟩,⟨Z3756,(R Z7768 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4914 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z5406 u90 90),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7014,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5107 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2318 u46 46),(R Z5648 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,(R (R Z7297 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),(R Z4559 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1496 u125 125),(R Z5196 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2582,(R Z5824 u117 117),Z2582,Z2582⟩,⟨Z3608,(R Z7588 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z663,Z4778,Z663,Z663⟩,⟨Z1750,(R (R Z5325 u90 90) u91 91),Z1750,Z1750⟩,⟨(R u62 Z2790 62),Z6890,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,(R Z7851 u44 44),Z3803,Z3803⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4946 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),(R Z5446 u91 91),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3102,(R Z7058 u28 28),Z3102,Z3102⟩,Z4099⟩⟩,⟨⟨⟨Z287,(R (R Z4332 u91 91) u106 106),Z287,Z287⟩,⟨(R u56 Z1197 56),(R (R Z5127 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2388 126),Z5693,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,Z7340,Z3437,Z3437⟩⟩,⟨⟨(R Z487 u90 90),(R Z4615 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u127 Z1583 127),(R (R Z5218 u91 91) u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2629,Z6269,Z2629,Z2629⟩,⟨Z3645,Z7654,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),(R Z4828 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,(R (R Z5353 u90 90) u106 106),Z1790,Z1790⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6923,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,Z3860⟩,⟨⟨Z1032,(R Z5019 u106 106),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R (R Z5473 u91 91) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),(R Z7085 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4148 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27817 ok27817)
