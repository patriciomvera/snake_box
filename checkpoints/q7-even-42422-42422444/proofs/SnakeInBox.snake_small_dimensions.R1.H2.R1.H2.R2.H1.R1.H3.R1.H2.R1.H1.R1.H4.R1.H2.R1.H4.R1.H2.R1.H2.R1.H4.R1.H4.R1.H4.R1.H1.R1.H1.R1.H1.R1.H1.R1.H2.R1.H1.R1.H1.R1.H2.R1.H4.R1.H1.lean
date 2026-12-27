import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s23600 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94563637493771) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 119859653066816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1144037459110920276) (lf 6376005711) (lf 6376005711)) (node (lf 1810621) (lf 93469494558756) (lf 1810621) (lf 1810621))) (node (node (lf 1138699) (lf 1144026463994478603) (lf 1138699) (lf 1138699)) (node (lf 97318457409680) (lf 7084387488397454164012) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510157849) (lf 1103492969312894996) (lf 6510157849) (lf 6510157849)) (node (lf 3326247) (lf 8191246185913173721150) (lf 3326247) (lf 3326247))) (node (node (lf 1204243) (lf 83568521297944) (lf 1204243) (lf 1204243)) (node (lf 1144019871287689374) (lf 139646433263668) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1859779) (lf 134705745166440) (lf 1859779) (lf 1859779)) (lf 3408225)) (node (node (lf 120407194820755) (lf 1144000075715477532) (lf 120407194820755) (lf 120407194820755)) (node (lf 57729259987013) (lf 1144016568389910586) (lf 57729259987013) (lf 57729259987013)) (node (lf 974947) (lf 7674638245168773726220) (lf 974947) (lf 974947)) (lf 85765531074571))) (node (node (node (lf 1335435) (lf 5771788299) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 119860458373196) (lf 12550758563) (lf 12550758563)) (node (lf 5436448785) (lf 9150593986731289870426) (lf 5436448785) (lf 5436448785)) (node (lf 17249018081) (lf 122058542137406) (lf 17249018081) (lf 17249018081))) (node (node (lf 112710479126669) (lf 9328951382) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578662) (lf 1144008871808499756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 16443064362) (lf 120410684874907) (lf 120410684874907)) (lf 3375413)) (node (node (lf 46732801155093) (lf 1116976278525362200) (lf 46732801155093) (lf 46732801155093)) (node (lf 1153027620231151800) (lf 981890277923356726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 82472499068936) (lf 1908841) (lf 1908841)) (lf 3441009)) (node (node (lf 103914386137229) (lf 112161729380396) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455614661) (lf 1035933474257272896) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859795) (lf 6125012668180596998164) (lf 1859795) (lf 1859795)) (lf 1144000075715018763))) (node (node (node (lf 9463472261) (lf 119856096297014) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 15435874390) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1103463281693196296) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 7305793448880598712356) (lf 3293449) (lf 3293449))) (node (node (lf 385035) (lf 139646433263627) (lf 385035) (lf 385035)) (node (lf 11585104749883086422042) (lf 102260219002932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 792723702625468452) (lf 52232909938767) (lf 52232909938767)) (lf 3309887)) (node (node (lf 84023517546408279781031942) (lf 139648446742556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 123151745466422) (lf 15235375299) (lf 15235375299)) (node (lf 1941675) (lf 7453340364479616499720) (lf 1941675) (lf 1941675)) (lf 3416479)) (node (node (lf 14966579355) (lf 14630469684) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1117002666804412488) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 84672461881366) (lf 8523800663) (lf 8523800663)) (lf 13690830859))) (node (node (node (lf 1368199) (lf 105558753935371) (lf 1368199) (lf 1368199)) (node (lf 1450159) (lf 139654620758136) (lf 1450159) (lf 1450159)) (node (lf 5839167561) (lf 1103478675124649996) (lf 5839167561) (lf 5839167561)) (node (lf 3244315) (lf 1044936280431722544) (lf 3244315) (lf 3244315))) (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (node (lf 35738356244535) (lf 1144026463994478644) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 134702523826218) (lf 1843297) (lf 1843297)) (lf 3375437)) (node (node (lf 84122707067016) (lf 85768618295324) (lf 84122707067016) (lf 84122707067016)) (node (lf 56630151028807) (lf 8043645209526441345082) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906480301) (lf 7231817308207136849932) (lf 15906480301) (lf 15906480301)) (lf 83572212269080)) (node (node (lf 8338730055520019054755) (lf 16643981366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 1008918473160179788) (lf 114912724082885) (lf 114912724082885)) (node (lf 1121531563521933496) (lf 104463939911706) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1138788)))) (node (node (node (node (lf 548899) (lf 981879282806915083) (lf 548899) (lf 548899)) (node (lf 126455515504774) (lf 136352327729216) (lf 126455515504774) (lf 126455515504774)) (node (lf 14027448519) (lf 1117019159478976596) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884832141374) (lf 111062083518506) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 614411) (lf 119856096297044) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 864785693166534700) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 1103472078725873686) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 8560226107782356140102) (lf 3260715) (lf 3260715))) (node (node (lf 10403094675) (lf 1143997876691976216) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 900822184887795766) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280612) (lf 1103509465208782916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391845)) (node (node (lf 8043492070650799079562) (lf 1116978477548617756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7047028807) (lf 9371954898024021098554) (lf 7047028807) (lf 7047028807)) (node (lf 1007699) (lf 936849886958714892) (lf 1007699) (lf 1007699)) (lf 918820095219302428))) (node (node (node (lf 1597603) (lf 123154631229492) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 136353133035596) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 9372063002007264231514) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 111063962566726) (lf 3162371) (lf 3162371))) (node (node (lf 112711552835717) (lf 1008926172627337306) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886417560) (lf 9150593961442522431532) (lf 12886417560) (lf 12886417560)) (node (lf 990912328639266970) (lf 16443277380) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506485)) (node (node (lf 86321931657363) (lf 10469425180) (lf 86321931657363) (lf 86321931657363)) (node (lf 4765294659) (lf 1144019866924613686) (lf 4765294659) (lf 4765294659)) (node (lf 8121032807) (lf 12349145096) (lf 8121032807) (lf 8121032807)) (lf 3359091)) (node (node (lf 990895282651873428) (lf 123156845821996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 114912455614601) (lf 105559827857472) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 104463537258516) (lf 2007157) (lf 2007157)) (lf 425995))) (node (node (node (lf 10000375941) (lf 139646432886795) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 126458467762266) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 1103472077786349576) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453))) (node (node (lf 1187975) (lf 702645110390882328) (lf 1187975) (lf 1187975)) (node (lf 102816351084699) (lf 1144016568389681204) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862875) (lf 1103490771363348516) (lf 140202833862875) (lf 140202833862875)) (lf 3440961)) (node (node (lf 86871620378758) (lf 8486276978811053899804) (lf 86871620378758) (lf 86871620378758)) (node (lf 55531042054213) (lf 1144034160575987766) (lf 55531042054213) (lf 55531042054213)) (node (lf 1663147) (lf 7674737322161552801800) (lf 1663147) (lf 1663147)) (lf 3539325)) (node (node (lf 1335331) (lf 16643981364) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 1117002666804428872) (lf 14698520779) (lf 14698520779)) (node (lf 7986667575) (lf 7231862349700968775702) (lf 7986667575) (lf 7986667575)) (lf 1138772))) (node (node (node (lf 9739988966106397196292) (lf 105559827677195) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 94563637559340) (lf 12819226791) (lf 12819226791)) (node (lf 8120967255) (lf 1103496267310956556) (lf 8120967255) (lf 8120967255)) (node (lf 3440925) (lf 999903583229689918) (lf 3440925) (lf 3440925))) (node (node (lf 3288473613) (lf 136349643374616) (lf 3288473613) (lf 3288473613)) (node (lf 69823216672815) (lf 126450682986548) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490641) (lf 134702523875376) (lf 141302345490641) (lf 141302345490641)) (lf 3539277)) (node (node (lf 1269787) (lf 7084387479601361141788) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 9371846811632964010042) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2089167) (lf 12349177868) (lf 2089167) (lf 2089167)) (lf 83572212531224)) (node (node (lf 10773132750418740527108) (lf 112162668904506) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130306155323589) (lf 1117004865827799116) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007675) (lf 114359544709146) (lf 1007675) (lf 1007675)) (lf 16644104312)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 13422477384) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 123152013983830) (lf 14966972619) (lf 14966972619)) (node (lf 17249067199) (lf 13154844740) (lf 17249067199) (lf 17249067199))) (node (node (lf 1663115) (lf 9328951380) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 918828887621337132) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002650) (lf 1103509462121775126) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3440941)) (node (node (lf 12013723795) (lf 918817893578801176) (lf 12013723795) (lf 12013723795)) (node (lf 106115691421881) (lf 1008908577555300406) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 1103496271471706186) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 15944730714125) (lf 1035913683048103964) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 9371846814931498893376) (lf 44535120437257) (lf 44535120437257)) (node (lf 111830139851395718072385586) (lf 7453367388276404027404) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85771235803164))) (node (node (node (lf 1409359877) (lf 139646432870411) (lf 1409359877) (lf 1409359877)) (node (lf 11068532857727317475340) (lf 15033172052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556881) (lf 1117019159478976612) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 127557308317776) (lf 3318163) (lf 3318163))) (node (node (lf 7527046280383705464964) (lf 1144034160575987723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136352328261784) (lf 112155286749236) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853149) (lf 13556998218) (lf 14832853149) (lf 14832853149)) (lf 3424567)) (node (node (lf 85772108734610) (lf 112160655638556) (lf 85772108734610) (lf 85772108734610)) (node (lf 13356277955) (lf 1035940071326974006) (lf 13356277955) (lf 13356277955)) (node (lf 8121032777) (lf 828759097586614280) (lf 8121032777) (lf 8121032777)) (lf 3424633)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 1008911876358930496) (lf 128106595131529) (lf 128106595131529)) (node (lf 958517) (lf 114359142055956) (lf 958517) (lf 958517)) (lf 1138742))) (node (node (node (lf 13221666949) (lf 102260219002891) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 126458870415456) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 1103486371437723656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260687) (lf 1044936280029069354) (lf 3260687) (lf 3260687))) (node (node (lf 1302667) (lf 94568200896536) (lf 1302667) (lf 1302667)) (node (lf 846779546229620890) (lf 1144019866924613684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202699612367) (lf 1103475378334548006) (lf 140202699612367) (lf 140202699612367)) (lf 3547567)) (node (node (lf 1677910037) (lf 1144000075715215388) (lf 1677910037) (lf 1677910037)) (node (lf 112713432342723) (lf 136347495727158) (lf 112713432342723) (lf 112713432342723)) (node (lf 893029) (lf 7453151215494289850380) (lf 893029) (lf 893029)) (lf 3441023)) (node (node (lf 3422904355) (lf 13422362678) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 1117002666804543560) (lf 1679437) (lf 1679437)) (node (lf 1693419988264583272) (lf 909828289865531414) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 14630838362))) (node (node (node (lf 9740205143287027277830) (lf 112155958018059) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4362477615) (lf 1144008871808237612) (lf 4362477615) (lf 4362477615)) (node (lf 8120885273) (lf 16442884116) (lf 8120885273) (lf 8120885273)) (node (lf 3195173) (lf 999906881764573252) (lf 3195173) (lf 3195173))) (node (node (lf 5436219409) (lf 774702704563159064) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405471) (lf 126450683002932) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 1103492971191943216) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277145)) (node (node (lf 85232590831888008332066826) (lf 837755299309240348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 927851487757353094) (lf 102260353433658) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315726385) (lf 111060070252556) (lf 7315726385) (lf 7315726385)) (lf 1008889888743620632)) (node (node (lf 94569074278532) (lf 12483067962) (lf 94569074278532) (lf 94569074278532)) (node (lf 8117504253868195217548) (lf 136347495612500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105581) (lf 6494019610548032061466) (lf 2105581) (lf 2105581)) (lf 17046683659)))) (node (node (node (node (lf 1204359) (lf 105557411659787) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 136352864600136) (lf 102815948431523) (lf 102815948431523)) (node (lf 1827023) (lf 136347495727190) (lf 1827023) (lf 1827023)) (node (lf 1153061708849987774) (lf 14899675230) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 81000833945388945089052676) (lf 119856096297046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461703188) (lf 981879282807242796) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350219) (lf 909811795379175450) (lf 122610379350219) (lf 122610379350219)) (lf 3178801)) (node (node (lf 1220629) (lf 1116976278525345816) (lf 1220629) (lf 1220629)) (node (lf 141300197744817) (lf 900825483422728246) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257863) (lf 76974940848136) (lf 15638257863) (lf 15638257863)) (lf 3457383)) (node (node (lf 86322065875085) (lf 11543167020) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047094345) (lf 105558888316992) (lf 7047094345) (lf 7047094345)) (node (lf 2007219) (lf 82473304375316) (lf 2007219) (lf 2007219)) (lf 1008892087766876188))) (node (node (node (lf 2483134469) (lf 9328820278) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 17046683732) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322190992) (lf 134701986570288) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761))) (node (node (lf 253969) (lf 1117015862219309152) (lf 253969) (lf 253969)) (node (lf 32439015923739) (lf 123151745204276) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 16443572328) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 126450682986550) (lf 13624729795) (lf 13624729795)) (node (lf 15638249672) (lf 909828288926007304) (lf 15638249672) (lf 15638249672)) (lf 3187075)) (node (node (lf 4228112407) (lf 13422362676) (lf 4228112407) (lf 4228112407)) (node (lf 8560226109437932765320) (lf 9371981922920320254016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121147495) (lf 909828289731313684) (lf 8121147495) (lf 8121147495)) (lf 12885426187))) (node (node (node (lf 319495) (lf 102261292744715) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 16643981412) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 1103496267042521096) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 855785096081817648) (lf 3227927) (lf 3227927))) (node (node (lf 1433735) (lf 109961363914776) (lf 1433735) (lf 1433735)) (node (lf 12953559213) (lf 1008918473160097844) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621479582) (lf 1103492970520854566) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227975)) (node (node (lf 101715094462613) (lf 918820090991263772) (lf 101715094462613) (lf 101715094462613)) (node (lf 109964384813188) (lf 7379562422871689527354) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315693613) (lf 6051225687487578062860) (lf 7315693613) (lf 7315693613)) (lf 702645114081869848)) (node (node (lf 15235063971) (lf 14630469686) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 1008918473160163404) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303956185273) (lf 90170288537626) (lf 141303956185273) (lf 141303956185273)) (lf 15033171979))) (node (node (node (lf 7379382255801213173892) (lf 1008918476045942860) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751783085) (lf 94563771793452) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120868937) (lf 1103478675661520916) (lf 8120868937) (lf 8120868937)) (node (lf 3211559) (lf 1044943977549987910) (lf 3211559) (lf 3211559))) (node (node (lf 11879456905) (lf 83568655499288) (lf 11879456905) (lf 11879456905)) (node (lf 140200551866543) (lf 1144034160575987764) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (lf 3473755)) (node (node (lf 120407194837147) (lf 9371810766343270563868) (lf 120407194837147) (lf 120407194837147)) (node (lf 1035941177349128326) (lf 1144016568389894202) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317388120112) (lf 7231889365801174908940) (lf 202317388120112) (lf 202317388120112)) (lf 774704900767711243)) (node (node (lf 10846928735012479320070) (lf 109964048269376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898083468) (lf 1117012562409111636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007261) (lf 909828290133966874) (lf 2007261) (lf 2007261)) (lf 94561624227851))))) (node (node (node (node (node (lf 286725) (lf 94567328809004) (lf 286725) (lf 286725)) (node (lf 95668720124038) (lf 123158187999296) (lf 95668720124038) (lf 95668720124038)) (node (lf 5302214727) (lf 126450683117652) (lf 5302214727) (lf 5302214727)) (node (lf 1153055660864929980) (lf 111061680865316) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 106507) (lf 5772050443) (lf 106507) (lf 106507)) (node (lf 105564995960976) (lf 8043618180232095678508) (lf 105564995960976) (lf 105564995960976)) (node (lf 8120967193) (lf 1103496267847827476) (lf 8120967193) (lf 8120967193)) (node (lf 3162411) (lf 7674737355146901635140) (lf 3162411) (lf 3162411))) (node (node (lf 1812111379) (lf 83568655515672) (lf 1812111379) (lf 1812111379)) (node (lf 9371810785588751483038) (lf 1117019159478976564) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859747) (lf 1103509464806129726) (lf 1859747) (lf 1859747)) (lf 3490145)) (node (node (lf 120409073901723) (lf 981870486714236956) (lf 120409073901723) (lf 120409073901723)) (node (lf 40136939708425) (lf 8265123232001670463546) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 855785093665898508) (lf 974931) (lf 974931)) (lf 837755296490422283))) (node (node (node (lf 1597579) (lf 9328836660) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 123158993305676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223433) (lf 1035947767908565082) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 127556100358206) (lf 17249018049) (lf 17249018049))) (node (node (lf 112711552868493) (lf 139646433148939) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578646) (lf 1008900880974135340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 16443113520) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797)) (node (node (lf 46732801187861) (lf 9150593950447406153752) (lf 46732801187861) (lf 46732801187861)) (node (lf 1153027620231151792) (lf 1008911876090232886) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274597) (lf 7231799291609604079624) (lf 7047274597) (lf 7047274597)) (lf 3457393)) (node (node (lf 121506572181645) (lf 11543412780) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147973) (lf 1116998268757901376) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859763) (lf 90169885884436) (lf 1859763) (lf 1859763)) (lf 1144000076588236828))) (node (node (node (lf 10000343173) (lf 123151745204235) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 16643981398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 7453367401470543560740) (lf 3326217) (lf 3326217))) (node (node (lf 647215) (lf 1117019160754192486) (lf 647215) (lf 647215)) (node (lf 103916399648923) (lf 981886979388424244) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 134702523777060) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 711652314142883974) (lf 774704901438930972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1613893) (lf 6711590966) (lf 1613893) (lf 1613893)) (node (lf 15906463915) (lf 7305793433487435923464) (lf 15906463915) (lf 15906463915)) (lf 3441021)) (node (node (lf 12819095703) (lf 15033172020) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 1144024264971288648) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800631) (lf 828747003898052630) (lf 8523800631) (lf 8523800631)) (lf 13691347020))) (node (node (node (lf 1630343) (lf 105558888153099) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 94561624293420) (lf 11745452199) (lf 11745452199)) (node (lf 8120885333) (lf 1103490769752735756) (lf 8120885333) (lf 8120885333)) (node (lf 3277083) (lf 7453340386469849055280) (lf 3277083) (lf 3277083))) (node (node (lf 7600842271574581133446) (lf 123155503644696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 69823350956091) (lf 5772050484) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338129) (lf 909820591472197674) (lf 6510338129) (lf 6510338129)) (lf 3391821)) (node (node (lf 101165338640532) (lf 1035913683047727132) (lf 101165338640532) (lf 101165338640532)) (node (lf 56630687899719) (lf 8265006138411358617658) (lf 56630687899719) (lf 56630687899719)) (node (lf 2089191) (lf 7453178237092054122508) (lf 2089191) (lf 2089191)) (lf 83572212285464)) (node (node (lf 1351717) (lf 17046683702) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 112156897624140) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410180968632) (lf 107762474844186) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 15435874315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 139650862661696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 1144050653250650196) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902398014) (lf 12349472816) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1155211) (lf 123151745449995) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 9371810775139363586092) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1103489670912180246) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 12013707411) (lf 900803493995544600) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 918836583665713206) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076771388835266596) (lf 1103496271203270726) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424613)) (node (node (lf 8043618172539944263818) (lf 981870487385358364) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4899528713) (lf 1144016568390025274) (lf 4899528713) (lf 4899528713)) (node (lf 1007667) (lf 1044936278015803404) (lf 1007667) (lf 1007667)) (lf 85767544340491))) (node (node (node (lf 7158066364012550996100) (lf 6711312395) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 139651667968076) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 1117015860944076896) (lf 123709085573321) (lf 123709085573321)) (node (lf 3187075) (lf 114362765934666) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 119853479051275) (lf 112711552966797) (lf 112711552966797)) (node (lf 16644571321) (lf 1116987273641754668) (lf 16644571321) (lf 16644571321)) (node (lf 999919527894007962) (lf 16443293766) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522869)) (node (node (lf 86321931657349) (lf 102265050841116) (lf 86321931657349) (lf 86321931657349)) (node (lf 5033730115) (lf 109956934729782) (lf 5033730115) (lf 5033730115)) (node (lf 7047274569) (lf 107761266884616) (lf 7047274569) (lf 7047274569)) (lf 3252619)) (node (node (lf 990895282651873420) (lf 11543543852) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128106595147913) (lf 1144019866924793920) (lf 128106595147913) (lf 128106595147913)) (node (lf 991349) (lf 107762072190996) (lf 991349) (lf 991349)) (lf 1138740))) (node (node (node (lf 11074117765) (lf 864793387331960843) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 136354072559706) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 1103473177297993736) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383))) (node (node (lf 1302673) (lf 702645110525100056) (lf 1302673) (lf 1302673)) (node (lf 855787295844221098) (lf 918839882200645684) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025195679) (lf 1103492970386636836) (lf 123710025195679) (lf 123710025195679)) (lf 3473729)) (node (node (lf 86871553228934) (lf 9371720694350722990108) (lf 86871553228934) (lf 86871553228934)) (node (lf 55531042086981) (lf 1117015860944044086) (lf 55531042086981) (lf 55531042086981)) (node (lf 15235375275) (lf 8560181037701221892104) (lf 15235375275) (lf 15235375275)) (lf 3359103)) (node (node (lf 2617548835) (lf 17046683700) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 1144024264971305032) (lf 14698537163) (lf 14698537163)) (node (lf 17114800375) (lf 7453223278585886048278) (lf 17114800375) (lf 17114800375)) (lf 704519))) (node (node (node (lf 79791760533807327459983364) (lf 1144019866924613643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433767) (lf 981879282806980652) (lf 1433767) (lf 1433767)) (node (lf 6510272537) (lf 936825696562053132) (lf 6510272537) (lf 6510272537)) (node (lf 3473693) (lf 891820490707484740) (lf 3473693) (lf 3473693))) (node (node (lf 5435957261) (lf 139648178307096) (lf 5435957261) (lf 5435957261)) (node (lf 96114251527134608856825886) (lf 136347495596084) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1153045214564942032) (lf 101166881923120) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244369)) (node (node (lf 32437673631771) (lf 837755298369716252) (lf 32437673631771) (lf 32437673631771)) (node (lf 98531217821735768226848774) (lf 8043699252721969889338) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2089135) (lf 104463000387596) (lf 2089135) (lf 2089135)) (lf 83571944112152)) (node (node (lf 10773348923200854310916) (lf 12482936890) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 9372062994310682837068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007725) (lf 6272631660065350516762) (lf 1007725) (lf 1007725)) (lf 16643981323)))) (node (node (node (node (lf 1335429) (lf 1144008871808172043) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 119860189937736) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695947) (lf 1117015860944044118) (lf 1695947) (lf 1695947)) (node (lf 141304358756543) (lf 13289062470) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1155085) (lf 136348770959444) (lf 1155085) (lf 1155085)) (node (lf 102266595197074) (lf 8265060173910305767468) (lf 102266595197074) (lf 102266595197074)) (node (lf 12765696389844702937114) (lf 16442933274) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3457325)) (node (node (lf 14161207443) (lf 83568655761432) (lf 14161207443) (lf 14161207443)) (node (lf 106115691421873) (lf 102261292744758) (lf 106115691421873) (lf 106115691421873)) (node (lf 56631493189671) (lf 1103509465611436106) (lf 56631493189671) (lf 56631493189671)) (lf 3359079)) (node (node (lf 156132597514252) (lf 1144000075715608604) (lf 156132597514252) (lf 156132597514252)) (node (lf 7047028805) (lf 8043699256020504772672) (lf 7047028805) (lf 7047028805)) (node (lf 2023669) (lf 7453376395475658784780) (lf 2023669) (lf 2023669)) (lf 981870486713761803))) (node (node (node (lf 2483101701) (lf 102258474139659) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 819284) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 1144040757645852772) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 127558247841886) (lf 3449251) (lf 3449251))) (node (node (lf 7527046286980976582794) (lf 1144034161448697946) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261784) (lf 5637586996) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305037) (lf 16443375696) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 83572884127876) (lf 10469670940) (lf 83572884127876) (lf 83572884127876)) (node (lf 13624713411) (lf 1144026463994478646) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 855785093397463048) (lf 136904835915977) (lf 136904835915977)) (lf 3449251)) (node (node (lf 2080595991) (lf 442420) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035209) (lf 9150593972437638709312) (lf 128107132035209) (lf 128107132035209)) (node (lf 2040053) (lf 7453223277486374420500) (lf 2040053) (lf 2040053)) (lf 12482723851))) (node (node (node (lf 13221798021) (lf 102263910203450) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (node (lf 6376054855) (lf 1103489669972656136) (lf 6376054855) (lf 6376054855)) (node (lf 3293455) (lf 7453340383171314171946) (lf 3293455) (lf 3293455))) (node (node (lf 1433739) (lf 10200973336) (lf 1433739) (lf 1433739)) (node (lf 12953559227) (lf 109956800512052) (lf 12953559227) (lf 12953559227)) (node (lf 140202699612319) (lf 1103478676869480486) (lf 140202699612319) (lf 140202699612319)) (lf 3195205)) (node (node (lf 1677910025) (lf 837755296490635292) (lf 1677910025) (lf 1677910025)) (node (lf 112713432342661) (lf 139646433263670) (lf 112713432342661) (lf 112713432342661)) (node (lf 893005) (lf 6272568601973985820684) (lf 893005) (lf 893005)) (lf 3473791)) (node (node (lf 11208532131) (lf 13690830902) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 9150620998433449492552) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303956300009) (lf 999900282413105174) (lf 141303956300009) (lf 141303956300009)) (lf 14630469643))) (node (node (node (lf 110511187370117) (lf 981896874993221643) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477613) (lf 837764092583657516) (lf 4362477613) (lf 4362477613)) (node (lf 6510256201) (lf 1103472078591655956) (lf 6510256201) (lf 6510256201)) (node (lf 3227941) (lf 1044942878038360132) (lf 3227941) (lf 3227941))) (node (node (lf 9731940489) (lf 8486276976612030644248) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117051) (lf 139646433148980) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752589668560) (lf 1103496269726875696) (lf 140752589668560) (lf 140752589668560)) (lf 3359067)) (node (node (lf 85232590957989897477251082) (lf 9150422815860589019164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8486430125394151096454) (lf 981886979388637242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315529777) (lf 114358605185036) (lf 7315529777) (lf 7315529777)) (lf 1116976279532273688)) (node (node (lf 11074289796) (lf 126456320278586) (lf 11074289796) (lf 11074289796)) (node (lf 8707800064226900869260) (lf 139646433149012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105565) (lf 7674611231267590848538) (lf 2105565) (lf 2105565)) (lf 17046790270)))) (node (node (node (node (lf 1335431) (lf 112155286732811) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 139651399532616) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 139646433263702) (lf 1712209) (lf 1712209)) (node (lf 17249067257) (lf 15570763880) (lf 17249067257) (lf 17249067257))) (node (node (lf 81000834017446539126980612) (lf 123151745466379) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716796102272647188) (lf 1008900880974118956) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350171) (lf 1103509462390210586) (lf 122610379350171) (lf 122610379350171)) (lf 3211569)) (node (node (lf 46732801122323) (lf 1143997876692221976) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115557171377) (lf 918839882200645686) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257831) (lf 7674476113383164837896) (lf 15638257831) (lf 15638257831)) (lf 3285391)) (node (node (lf 103914386186389) (lf 102266124582956) (lf 103914386186389) (lf 103914386186389)) (node (lf 5436416009) (lf 981890277923520576) (lf 5436416009) (lf 5436416009)) (node (lf 2023651) (lf 6272568606372032331796) (lf 2023651) (lf 2023651)) (lf 85768618082315))) (node (node (node (lf 4630618117) (lf 5771804683) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 14630469718) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 16443179131) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211529) (lf 8560081973902582349860) (lf 3211529) (lf 3211529))) (node (node (lf 385041) (lf 1144037459110920203) (lf 385041) (lf 385041)) (node (lf 11585104751532957909034) (lf 6711328820) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034775) (lf 1103473179177041956) (lf 53332690034775) (lf 53332690034775)) (lf 3506491)) (node (node (lf 47832447000599) (lf 10469802012) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161600707) (lf 136347495596086) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093896) (lf 936849886690279432) (lf 136355080093896) (lf 136355080093896)) (lf 3219847)) (node (node (lf 6375858207) (lf 13690830900) (lf 6375858207) (lf 6375858207)) (node (lf 1044945627757707400) (lf 109956934828104) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121147479) (lf 8560145015501272629268) (lf 8121147479) (lf 8121147479)) (lf 12886040640))) (node (node (node (lf 581639) (lf 1144016568389681163) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 17046683748) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1103503963624030216) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 882806693846089776) (lf 3277079) (lf 3277079))) (node (node (lf 1695879) (lf 112160387203096) (lf 1695879) (lf 1695879)) (node (lf 12953559197) (lf 112156897542196) (lf 12953559197) (lf 12953559197)) (node (lf 9371954918371161129118) (lf 1103496269055787046) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260743)) (node (node (lf 101715094462601) (lf 85767678771228) (lf 101715094462601) (lf 101715094462601)) (node (lf 112163408068740) (lf 7527136375461634375738) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315497005) (lf 6272586616372495335436) (lf 7315497005) (lf 7315497005)) (lf 10201653272)) (node (node (lf 11476983971) (lf 15033172022) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386380) (lf 112156897607756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1153058410315284712) (lf 91269800181786) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 15033524320))) (node (node (node (lf 900799099506311300) (lf 112156897542155) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 981879282806997036) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704851481) (lf 134702523645972) (lf 5704851481) (lf 5704851481)) (node (lf 3227943) (lf 936859785516154954) (lf 3227943) (lf 3227943))) (node (node (lf 14026940553) (lf 1116976278525083672) (lf 14026940553) (lf 14026940553)) (node (lf 140200551866527) (lf 1144037459110920244) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806339) (lf 134703463465030) (lf 6778806339) (lf 6778806339)) (lf 3490139)) (node (node (lf 102814874558611) (lf 85767679016988) (lf 102814874558611) (lf 102814874558611)) (node (lf 1646665) (lf 1008908577555529786) (lf 1646665) (lf 1646665)) (node (lf 1657384043480219696) (lf 7305676342096147333132) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 774704907143184412)) (node (node (lf 10847144907794593103878) (lf 112163071557696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1144034160575987796) (lf 1695823) (lf 1695823)) (node (lf 2007229) (lf 999900282681540634) (lf 2007229) (lf 2007229)) (lf 837764092583575563))))) (node (node (node (node (node (lf 548869) (lf 94563771711499) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 12885721152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 136347495727188) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 12349390886) (lf 2089087) (lf 2089087))) (node (node (lf 221195) (lf 9328836692) (lf 221195) (lf 221195)) (node (lf 105564995944592) (lf 9150422824656682041388) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120770585) (lf 1103509461987557396) (lf 8120770585) (lf 8120770585)) (node (lf 3195179) (lf 8560181070686570725444) (lf 3195179) (lf 3195179))) (node (node (lf 1812127763) (lf 1008889885857595416) (lf 1812127763) (lf 1812127763)) (node (lf 1144019871287591070) (lf 1144050653250650164) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 57731139018789) (lf 1103490773510832196) (lf 57731139018789) (lf 57731139018789)) (lf 3514795)) (node (node (lf 120409073868947) (lf 1008892084881113116) (lf 120409073868947) (lf 120409073868947)) (node (lf 5436416071) (lf 981886980059775034) (lf 5436416071) (lf 5436416071)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899)) (lf 864776894657298443))) (node (node (node (lf 1335443) (lf 119852807651339) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 13691027532) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1117012562409193562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 108864805060676) (lf 17248821441) (lf 17248821441))) (node (node (lf 95118293049477) (lf 139647305891926) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 1035922479141011500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 2007224) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424565)) (node (node (lf 83417800140907063963435012) (lf 94568469331996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1153027620096901296) (lf 105559827677238) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500755045) (lf 7453160220494521352200) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 846763051944411276) (lf 11543429164) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 110514274869385) (lf 1144019866924777536) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 93468420816916) (lf 1728691) (lf 1728691)) (lf 11543085067))) (node (node (node (lf 11074084997) (lf 123154631229494) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 17046683734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933443) (lf 1103466580228128776) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149))) (node (node (lf 81605370723245044590002182) (lf 1144050654123114616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015911276699) (lf 1008908577555300404) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 101166076616740) (lf 69825364451407) (lf 69825364451407)) (lf 3375425)) (node (node (lf 711652314142883974) (lf 8043555121041219354652) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 46734412161093) (lf 136347495612470) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859787) (lf 7674728314962298044424) (lf 1859787) (lf 1859787)) (lf 3473789)) (node (node (lf 14966579351) (lf 819252) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 1008916274136924232) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798679) (lf 12349259798) (lf 7986798679) (lf 7986798679)) (lf 1106004))) (node (node (node (lf 1122313) (lf 981890277923356683) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 837764092583641132) (lf 12819226795) (lf 12819226795)) (node (lf 5839167513) (lf 1103492968776024076) (lf 5839167513) (lf 5839167513)) (node (lf 3375389) (lf 882809992917844030) (lf 3375389) (lf 3375389))) (node (node (lf 1187857) (lf 10201366552) (lf 1187857) (lf 1187857)) (node (lf 69823350956087) (lf 119852807913524) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818512) (lf 1103509463463952426) (lf 193520556818512) (lf 193520556818512)) (lf 3457357)) (node (node (lf 101165338640520) (lf 1116978477548355612) (lf 101165338640520) (lf 101165338640520)) (node (lf 98530627489893313900199942) (lf 864793389747929146) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892559) (lf 90169349013516) (lf 1892559) (lf 1892559)) (lf 837753097467133963)) (node (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 1008918473428697164) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040507) (lf 108861986488346) (lf 1040507) (lf 1040507)) (lf 15436177510)))) (node (node (node (node (lf 1106053) (lf 1008900883859898412) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 112163608428616) (lf 1400875) (lf 1400875)) (node (lf 1712335) (lf 119853479051350) (lf 1712335) (lf 1712335)) (node (lf 1720444884831944766) (lf 111062486171696) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1269899) (lf 123154631229524) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 900814489111822380) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 1103490770423824406) (lf 50033349713947) (lf 50033349713947)) (lf 3375405)) (node (node (lf 14161191059) (lf 900803494129762328) (lf 14161191059) (lf 14161191059)) (node (lf 21475369022) (lf 102260219002934) (lf 21475369022) (lf 21475369022)) (node (lf 107598678076773038304034852) (lf 1103503967784779846) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457381)) (node (node (lf 8043618172539877081226) (lf 9371927859933582409756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729259986953) (lf 9371981919621785370682) (lf 57729259986953) (lf 57729259986953)) (node (lf 811059) (lf 7231979437793722482700) (lf 811059) (lf 811059)) (lf 85771235786780))) (node (node (node (lf 1089541) (lf 126453166161972) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 704596) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 1144037459110953056) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227907) (lf 122059347443786) (lf 3227907) (lf 3227907))) (node (node (lf 6346382602072256233604) (lf 119856096378970) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136352328261784) (lf 102258474139700) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305051) (lf 13556949066) (lf 15101305051) (lf 15101305051)) (lf 3359031)) (node (node (lf 702645114753925252) (lf 105563585773596) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 5033746499) (lf 1144024264971190326) (lf 5033746499) (lf 5033746499)) (node (lf 8121032805) (lf 108860778528776) (lf 8121032805) (lf 8121032805)) (lf 3375481)) (node (node (lf 8117414155484147122316) (lf 126455380754476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107132035269) (lf 981890278594658368) (lf 128107132035269) (lf 128107132035269)) (node (lf 958565) (lf 108861583835156) (lf 958565) (lf 958565)) (lf 1105974))) (node (node (node (lf 13221601413) (lf 900822184887795723) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 139652607492186) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860928987282) (lf 1103478674856214536) (lf 119860928987282) (lf 119860928987282)) (node (lf 3211535) (lf 855785095679164458) (lf 3211535) (lf 3211535))) (node (node (lf 1433745) (lf 9150287705672744402968) (lf 1433745) (lf 1433745)) (node (lf 855787295844221082) (lf 105558753935412) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862863) (lf 1103496268921569316) (lf 140202833862863) (lf 140202833862863)) (lf 3506497)) (node (node (lf 1253401) (lf 85768618278940) (lf 1253401) (lf 1253401)) (node (lf 97926090784102505085681668) (lf 1144037459110920246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757540335786) (lf 8560226073697495678984) (lf 129757540335786) (lf 129757540335786)) (lf 3383707)) (node (node (lf 2885984291) (lf 12482723894) (lf 2885984291) (lf 2885984291)) (node (lf 14698504387) (lf 9150593976835685220424) (lf 14698504387) (lf 14698504387)) (node (lf 16712130791) (lf 7674584207470803320854) (lf 16712130791) (lf 16712130791)) (lf 1106006))) (node (node (node (lf 9740205138888510980100) (lf 112155823800331) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564847) (lf 1008900880973856812) (lf 1564847) (lf 1564847)) (node (lf 8120885321) (lf 1103509461450686476) (lf 8120885321) (lf 8120885321)) (node (lf 3490077) (lf 909834889216999492) (lf 3490077) (lf 3490077))) (node (node (lf 3288473609) (lf 7379472332187444281368) (lf 3288473609) (lf 3288473609)) (node (lf 96114251527134608588390430) (lf 139646433132596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709958095056) (lf 1103489672657010736) (lf 123709958095056) (lf 123709958095056)) (lf 3490133)) (node (node (lf 50031738724379) (lf 8043618171436002656284) (lf 50031738724379) (lf 50031738724379)) (node (lf 113812943986883) (lf 9150503897146556252218) (lf 113812943986883) (lf 113812943986883)) (node (lf 17114652879) (lf 107761535320076) (lf 17114652879) (lf 17114652879)) (lf 83572212547608)) (node (node (lf 94569074278532) (lf 119859250413626) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323533) (lf 123151745466452) (lf 130306155323533) (lf 130306155323533)) (node (lf 208915397509228) (lf 6493992588950267789338) (lf 208915397509228) (lf 208915397509228)) (lf 16644137080)))) (node (node (node (node (lf 1597573) (lf 3624304651) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 123158724870216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972615) (lf 1144037459110920278) (lf 14966972615) (lf 14966972615)) (node (lf 17114783935) (lf 13557497930) (lf 17114783935) (lf 17114783935))) (node (node (lf 42334217805837) (lf 139646433132555) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 918828888695078956) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388194831515674) (lf 765696606900404250) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3506477)) (node (node (lf 12013756563) (lf 1008889885857841176) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1035930175722176566) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238713586335814) (lf 1103509466014089296) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3408231)) (node (node (lf 1279038238836817932) (lf 9372062967922403770396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4899512329) (lf 918839883811356736) (lf 4899512329) (lf 4899512329)) (node (lf 2007267) (lf 8191264172823892541452) (lf 2007267) (lf 2007267)) (lf 981870490002604060))) (node (node (node (lf 4630585349) (lf 105557411676171) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 15435874388) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322191048) (lf 1144050653250650212) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3482023) (lf 828759099465662500) (lf 3482023) (lf 3482023))) (node (node (lf 7527046286980775231620) (lf 123152013983755) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1531963) (lf 5771804724) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 13959651408) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 85771907383428) (lf 10469687324) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161584323) (lf 5772050486) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093896) (lf 882806691161735176) (lf 136355080093896) (lf 136355080093896)) (lf 3473785)) (node (node (lf 4228112411) (lf 12482723892) (lf 4228112411) (lf 4228112411)) (node (lf 1044949476249747652) (lf 9371954901322555981888) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023543) (lf 855785094202769428) (lf 2023543) (lf 2023543)) (lf 12483387450))) (node (node (node (lf 73735) (lf 102260353220619) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (node (lf 6376054807) (lf 1103490769484300296) (lf 6376054807) (lf 6376054807)) (node (lf 3195157) (lf 8191210146121038413866) (lf 3195157) (lf 3195157))) (node (node (lf 1695883) (lf 10200989720) (lf 1695883) (lf 1695883)) (node (lf 12685107373) (lf 109956934729780) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479630) (lf 1103489671985922086) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162439)) (node (node (lf 1677893641) (lf 864776894657511452) (lf 1677893641) (lf 1677893641)) (node (lf 112163609419970) (lf 1144040757645852726) (lf 112163609419970) (lf 112163609419970)) (node (lf 892973) (lf 7231799293808627335180) (lf 892973) (lf 892973)) (lf 3506559)) (node (node (lf 11476967587) (lf 688182) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 112155958083660) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303956299961) (lf 7305766419586253045782) (lf 141303956299961) (lf 141303956299961)) (lf 14630871130))) (node (node (node (lf 110511187435657) (lf 981896878281670732) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 864785690750533676) (lf 3288702993) (lf 3288702993)) (node (lf 8120967253) (lf 1103473178103300116) (lf 8120967253) (lf 8120967253)) (node (lf 3309861) (lf 936857586492899398) (lf 3309861) (lf 3309861))) (node (node (lf 11879456909) (lf 9150359763266782461976) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117039) (lf 1008926169741606964) (lf 140200686117039) (lf 140200686117039)) (node (lf 140752589652176) (lf 1103509463866605616) (lf 140752589652176) (lf 140752589652176)) (lf 3391835)) (node (node (lf 85232590957989897410068490) (lf 9371783744745506291740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1035937878814244998) (lf 1008908577555513402) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047094321) (lf 7453223273088327909388) (lf 7047094321) (lf 7047094321)) (lf 10469212171)) (node (node (lf 11544076420) (lf 136351925076026) (lf 11544076420) (lf 11544076420)) (node (lf 8707854109071898132620) (lf 119853479051348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105533) (lf 855785094605422618) (lf 2105533) (lf 2105533)) (lf 94561490010123)))) (node (node (node (node (lf 1597575) (lf 5637570571) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 13690896460) (lf 12550774955) (lf 12550774955)) (node (lf 5436448841) (lf 1144050653250650198) (lf 5436448841) (lf 5436448841)) (node (lf 17249067233) (lf 111063425695806) (lf 17249067233) (lf 17249067233))) (node (node (lf 95117487743109) (lf 123154631229526) (lf 95117487743109) (lf 95117487743109)) (node (lf 1387172460461588500) (lf 94564711563308) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 16443015204) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 29139004497941) (lf 1008889885857857560) (lf 29139004497941) (lf 29139004497941)) (node (lf 141300197695665) (lf 105558753935414) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959)) (lf 3375473)) (node (node (lf 103914386186381) (lf 105564659515436) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729796874249) (lf 1008911876090396736) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023635) (lf 7010438369321756573716) (lf 2023635) (lf 2023635)) (lf 85771235917852))) (node (node (node (lf 2483200005) (lf 9328836662) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 15033172054) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 134705744666728) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227913) (lf 909828290805055524) (lf 3227913) (lf 3227913))) (node (node (lf 90119) (lf 1144037459983581280) (lf 90119) (lf 90119)) (node (lf 11585104751532957909018) (lf 139646432886836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 1103475378200330276) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 84022336846697872777953286) (lf 126454307012636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235342531) (lf 139646433132598) (lf 15235342531) (lf 15235342531)) (node (lf 16644907208) (lf 999900281473581064) (lf 16644907208) (lf 16644907208)) (lf 3375485)) (node (node (lf 10671579287) (lf 688180) (lf 10671579287) (lf 10671579287)) (node (lf 1044949476249747592) (lf 1008916274136907848) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8121147447) (lf 7674755343157132083220) (lf 8121147447) (lf 8121147447)) (lf 13422878792))) (node (node (node (lf 1122439) (lf 900825483422728203) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038389123694614) (lf 1103509461182251016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293463) (lf 891813893100847152) (lf 3293463) (lf 3293463))) (node (node (lf 1433759) (lf 10201235480) (lf 1433759) (lf 1433759)) (node (lf 12684992669) (lf 1035940071326974004) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621381278) (lf 1103509463195516966) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3293511)) (node (node (lf 101715094446217) (lf 981870486713974812) (lf 101715094446217) (lf 101715094446217)) (node (lf 112163609419908) (lf 864793388674187322) (lf 112163609419908) (lf 112163609419908)) (node (lf 1941709) (lf 6493947545257412608012) (lf 1941709) (lf 1941709)) (lf 10201686040)) (node (node (lf 12013887651) (lf 819254) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 1035940071327039564) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9445854497302812360888) (lf 93468823470106) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1106020))) (node (node (node (lf 900803497552822404) (lf 112159514984524) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 864788446912544912) (lf 94564711317548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120868889) (lf 1103489670777962516) (lf 8120868889) (lf 8120868889)) (node (lf 3260711) (lf 999910180299456586) (lf 3260711) (lf 3260711))) (node (node (lf 14027202705) (lf 1143997876691959832) (lf 14027202705) (lf 14027202705)) (node (lf 864796144299262110) (lf 126450683117620) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024067) (lf 134703731900490) (lf 6913024067) (lf 6913024067)) (lf 3539291)) (node (node (lf 120407060603027) (lf 981870486714220572) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120453701) (lf 102261292974138) (lf 44535120453701) (lf 44535120453701)) (node (lf 958547) (lf 7453250294686092181516) (lf 958547) (lf 958547)) (lf 85765396856843)) (node (node (lf 10847144912192639614982) (lf 12885590080) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 123152013983828) (lf 5436465227) (lf 5436465227)) (node (lf 1941725) (lf 7674701303260138422298) (lf 1941725) (lf 1941725)) (lf 864785690750451723))))) (node (node (node (node (node (lf 286739) (lf 94567328825388) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 126456722931776) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027448523) (lf 139646433263700) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884832141406) (lf 111061815083046) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 352267) (lf 119852807913483) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 9371783753541599313964) (lf 1466419) (lf 1466419)) (node (lf 12691900407449786056728) (lf 16442900502) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3244331) (lf 8560226106682844512324) (lf 3244331) (lf 3244331))) (node (node (lf 10134659219) (lf 1035911484024471576) (lf 10134659219) (lf 10134659219)) (node (lf 1144019321196232862) (lf 864793387331960886) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304280644) (lf 1103496271069052996) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375461)) (node (node (lf 6862900449933387776138) (lf 85768618557468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 44535120453641) (lf 9371927876426256826426) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007715) (lf 909828289194442764) (lf 1007715) (lf 1007715)) (lf 918820090991050763))) (node (node (node (lf 1597587) (lf 119856096297012) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 126457528238156) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858317001) (lf 1144034160576069722) (lf 114912858317001) (lf 114912858317001)) (node (lf 1157564758855778496) (lf 111063828348996) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 112710479093893) (lf 1008926169741606923) (lf 112710479093893) (lf 112710479093893)) (node (lf 136902151184537) (lf 1116987273641639980) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253801626) (lf 16443228222) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473717)) (node (node (lf 83418980732527781374738436) (lf 10469408796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1597507) (lf 1035933474257109046) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 84671522357256) (lf 57731273498697) (lf 57731273498697)) (lf 3539313)) (node (node (lf 990878240020267148) (lf 119858310889516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107132035271) (lf 1008911876090413120) (lf 128107132035271) (lf 128107132035271)) (node (lf 1108019663920054450) (lf 12349243412) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1105972))) (node (node (node (lf 13221568645) (lf 6711328779) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 14630551642) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 16442785800) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 7453376408669798318116) (lf 3244301) (lf 3244301))) (node (node (lf 1187979) (lf 85772107743256) (lf 1187979) (lf 1187979)) (node (lf 105015911211163) (lf 102261292744756) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 1103489671851704356) (lf 123710025195727) (lf 123710025195727)) (lf 3408193)) (node (node (lf 83573018345606) (lf 774704904525938716) (lf 83573018345606) (lf 83573018345606)) (node (lf 55530505183301) (lf 139646433148982) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859755) (lf 8560172030501967134728) (lf 1859755) (lf 1859755)) (lf 3506557)) (node (node (lf 14966841503) (lf 15435874356) (lf 14966841503) (lf 14966841503)) (node (lf 13758980291) (lf 109957874368584) (lf 13758980291) (lf 13758980291)) (node (lf 7986798647) (lf 111060741341206) (lf 7986798647) (lf 7986798647)) (lf 688139))) (node (node (node (lf 13745036271621) (lf 1008911876090232843) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433771) (lf 864785690750517292) (lf 1433771) (lf 1433771)) (node (lf 6510272585) (lf 909804098797781004) (lf 6510272585) (lf 6510272585)) (node (lf 3391773) (lf 909831590682116158) (lf 3391773) (lf 3391773))) (node (node (lf 1140957193) (lf 126454038577176) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705591) (lf 123151745450036) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212113) (lf 101166881873968) (lf 123710025212113) (lf 123710025212113)) (lf 3490125)) (node (node (lf 101165338624136) (lf 1144000075715231772) (lf 101165338624136) (lf 101165338624136)) (node (lf 98531217785703672605851654) (lf 8486367067296275890234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892527) (lf 93467883945996) (lf 1892527) (lf 1892527)) (lf 864774695634010123)) (node (node (lf 55528894275589) (lf 109963645616186) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793849485) (lf 1035940071327170636) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007707) (lf 111061009776666) (lf 1007707) (lf 1007707)) (lf 16643981319)))) (node (node (node (node (lf 1138821) (lf 94564711235595) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 13422461000) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 1117012562409111638) (lf 13893198023) (lf 13893198023)) (node (lf 17249067231) (lf 12752191550) (lf 17249067231) (lf 17249067231))) (node (node (lf 1400971) (lf 6711574539) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 900814489246040108) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 1103503964563554326) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391789)) (node (node (lf 10403111059) (lf 8265042148516679974936) (lf 10403111059) (lf 10403111059)) (node (lf 21475369008) (lf 102260353220662) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 1103509465343000646) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 5436416069) (lf 9372062984415078187066) (lf 5436416069) (lf 5436416069)) (node (lf 679987) (lf 7453340366678639755276) (lf 679987) (lf 679987)) (lf 85767678558219))) (node (node (node (lf 872488965) (lf 136348770959412) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292748) (lf 14630469716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724066449) (lf 9372063005305799114848) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293443) (lf 127556905664586) (lf 3293443) (lf 3293443))) (node (node (lf 7526974222789667537028) (lf 1117012563684425818) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16644513944) (lf 105557411676212) (lf 16644513944) (lf 16644513944)) (node (lf 14832853197) (lf 16443326538) (lf 14832853197) (lf 14832853197)) (lf 3408183)) (node (node (lf 702645114753925252) (lf 109961632350236) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 6644359235) (lf 112156897542198) (lf 6644359235) (lf 6644359235)) (node (lf 7047258185) (lf 111059801817096) (lf 7047258185) (lf 7047258185)) (lf 3408249)) (node (node (lf 990895282651824268) (lf 136350985551916) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 114912455598217) (lf 8486484164185122619456) (lf 114912455598217) (lf 114912455598217)) (node (lf 958549) (lf 111060607123476) (lf 958549) (lf 958549)) (lf 442379))) (node (node (node (lf 11074183301) (lf 918836583665713163) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 15033204832) (lf 3288719403) (lf 3288719403)) (node (lf 5704818709) (lf 134702523547656) (lf 5704818709) (lf 5704818709)) (node (lf 3244303) (lf 999900283755282474) (lf 3244303) (lf 3244303))) (node (node (lf 1695889) (lf 9371648634557661675544) (lf 1695889) (lf 1695889)) (node (lf 855787295844155546) (lf 981890277923356724) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202833862815) (lf 1103509463061299236) (lf 140202833862815) (lf 140202833862815)) (lf 3522881)) (node (node (lf 13745439023113) (lf 1116978477548339228) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 126450683117622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 81373255860236) (lf 1941613) (lf 1941613)) (lf 3408255)) (node (node (lf 2886000675) (lf 12885426230) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 1035937872303915080) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929)) (lf 704523))) (node (node (node (lf 9740205143286557491204) (lf 112159514853452) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 94564711301164) (lf 1450033) (lf 1450033)) (node (lf 5839069209) (lf 675621316220600340) (lf 5839069209) (lf 5839069209)) (node (lf 3522845) (lf 936856486981271620) (lf 3522845) (lf 3522845))) (node (node (lf 5435957257) (lf 774702704428941336) (lf 5435957257) (lf 5435957257)) (node (lf 106115691405487) (lf 119852807929908) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589668572) (lf 1103490772168654896) (lf 140752589668572) (lf 140752589668572)) (lf 3359063)) (node (node (lf 85231410240267290920763402) (lf 8264979100320919928860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127007083520195) (lf 9371864826031473524794) (lf 127007083520195) (lf 127007083520195)) (node (lf 139653413453998) (lf 108861046964236) (lf 139653413453998) (lf 139653413453998)) (lf 981868290979348504)) (node (node (lf 11544076450) (lf 123157785346106) (lf 11544076450) (lf 11544076450)) (node (lf 8707854109071898132676) (lf 6711590996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105589) (lf 7453223280784909303834) (lf 2105589) (lf 2105589)) (lf 17046757502)))) (node (node (node (node (lf 1138823) (lf 102258474123275) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 13422592072) (lf 11745468587) (lf 11745468587)) (node (lf 1695943) (lf 126450683117654) (lf 1695943) (lf 1695943)) (node (lf 17114587327) (lf 13960151120) (lf 17114587327) (lf 17114587327))) (node (node (lf 80999653353768227677749252) (lf 139647305891924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460461703204) (lf 94563772039212) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825607806998102042) (lf 765696607303057434) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522861)) (node (node (lf 14161240211) (lf 83569595285528) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 1144016568389681206) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400238713586335782) (lf 1103509466953613406) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3424615)) (node (node (lf 156132597465100) (lf 11543150636) (lf 156132597465100) (lf 156132597465100)) (node (lf 57729259970569) (lf 9371864829330008408128) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007251) (lf 5682272796012252938260) (lf 2007251) (lf 2007251)) (lf 1008892084880637963))) (node (node (node (lf 1409392645) (lf 5637586955) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 16643981396) (lf 95119232770189) (lf 95119232770189)) (node (lf 941365585509941392) (lf 134700107522068) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3383707) (lf 7231916400593078714404) (lf 3383707) (lf 3383707))) (node (node (lf 139275) (lf 123154631262304) (lf 139275) (lf 139275)) (node (lf 34638576050203) (lf 119852807667764) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 16443490398) (lf 14832738461) (lf 14832738461)) (lf 3440955)) (node (node (lf 85772108734596) (lf 119857237147676) (lf 85772108734596) (lf 85772108734596)) (node (lf 15235326147) (lf 6711574582) (lf 15235326147) (lf 15235326147)) (node (lf 16644907238) (lf 891813890416492552) (lf 16644907238) (lf 16644907238)) (lf 3539321)) (node (node (lf 6375596059) (lf 12885426228) (lf 6375596059) (lf 6375596059)) (node (lf 936859236700815496) (lf 1144019866924908608) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523817079) (lf 891813891221798932) (lf 8523817079) (lf 8523817079)) (lf 12885426183))) (node (node (node (lf 188423) (lf 981886979388424203) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 15435874404) (lf 4228243499) (lf 4228243499)) (node (lf 5839052823) (lf 1103492968507588616) (lf 5839052823) (lf 5839052823)) (node (lf 3162391) (lf 7674755355251759988778) (lf 3162391) (lf 3162391))) (node (node (lf 1302663) (lf 102264782405656) (lf 1302663) (lf 1302663)) (node (lf 12685107357) (lf 112155823800372) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 1103490771497566246) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211591)) (node (node (lf 84122774184073) (lf 900805692213346332) (lf 84122774184073) (lf 84122774184073)) (node (lf 918844288368394372) (lf 1144050653250650166) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693645) (lf 7453160222693544607756) (lf 7315693645) (lf 7315693645)) (lf 3539327)) (node (node (lf 12013838499) (lf 704566) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 981896874993287244) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775456441) (lf 8191210135125922136086) (lf 136905775456441) (lf 136905775456441)) (lf 15033491552))) (node (node (node (lf 684626317392527492) (lf 1008918473160097803) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681342992) (lf 94563637575724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510256153) (lf 1103475377126588436) (lf 6510256153) (lf 6510256153)) (node (lf 3162407) (lf 999907981276201030) (lf 3162407) (lf 3162407))) (node (node (lf 14026940557) (lf 83568521281560) (lf 14026940557) (lf 14026940557)) (node (lf 140200686117023) (lf 119853479051316) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683)) (lf 3440987)) (node (node (lf 102815008792731) (lf 9150449837458353291292) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035941177416278150) (lf 102261292957754) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317388120144) (lf 7010528436916257636364) (lf 202317388120144) (lf 202317388120144)) (lf 10470121500)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1035947767908483156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 882806692369694746) (lf 2007277) (lf 2007277)) (lf 94567328546860)))) (node (node (node (node (lf 1204363) (lf 9328820276) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 13690912844) (lf 12550791339) (lf 12550791339)) (node (lf 6510223437) (lf 1008926170010091610) (lf 6510223437) (lf 6510223437)) (node (lf 17249067201) (lf 114361960628286) (lf 17249067201) (lf 17249067201))) (node (node (lf 95118293082253) (lf 6711590923) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 1035922479140995116) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 16443031590) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 46731190542357) (lf 83569595301912) (lf 46731190542357) (lf 46731190542357)) (node (lf 9445602264933595545776) (lf 105558888153142) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076843046387410583718) (lf 7010429355525432049672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408241)) (node (node (lf 121506572230797) (lf 109962706092076) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028745) (lf 105559827841088) (lf 7047028745) (lf 7047028745)) (node (lf 2023603) (lf 7453160227091591118868) (lf 2023603) (lf 2023603)) (lf 1116978478823964700))) (node (node (node (lf 4630814725) (lf 119852807667723) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 819286) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681))) (node (node (lf 253963) (lf 136348770959460) (lf 253963) (lf 253963)) (node (lf 11585104751532957843482) (lf 864793387331960884) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701911) (lf 1103478676735262756) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 84023517438318590189256710) (lf 136349911810076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161633475) (lf 119852807929910) (lf 14161633475) (lf 14161633475)) (node (lf 1941707) (lf 1044936277747367944) (lf 1941707) (lf 1941707)) (lf 3391869)) (node (node (lf 12819095707) (lf 704564) (lf 12819095707) (lf 12819095707)) (node (lf 1044949476249731208) (lf 109957874352200) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523800679) (lf 8191264177221939052564) (lf 8523800679) (lf 8523800679)) (lf 13691314252))) (node (node (node (lf 1237127) (lf 918839882200645643) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (node (lf 6510272597) (lf 1103472078054785036) (lf 6510272597) (lf 6510272597)) (node (lf 3162395) (lf 999900284157935664) (lf 3162395) (lf 3162395))) (node (node (lf 1695903) (lf 10201251864) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 1117004865827602484) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 1103478677137915946) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3342663)) (node (node (lf 828746454143238280) (lf 1008892084880850972) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 56629748359235) (lf 864793388808405050) (lf 56629748359235) (lf 56629748359235)) (node (lf 1941677) (lf 828747003226963980) (lf 1941677) (lf 1941677)) (lf 774702701744422923)) (node (node (lf 15235113123) (lf 15435874358) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531337228) (lf 1117004865827668044) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1153058410315284664) (lf 12349292570) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 819211))) (node (node (node (lf 900803498022609030) (lf 1117004867103031372) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105564995961004) (lf 1144008871808253996) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967241) (lf 1103490770289606676) (lf 8120967241) (lf 8120967241)) (node (lf 3309863) (lf 1044946176573243466) (lf 3309863) (lf 3309863))) (node (node (lf 936845489248239752) (lf 918817891968008216) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1144019871287689390) (lf 136347495727156) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1892579) (lf 134705074077790) (lf 1892579) (lf 1892579)) (lf 3318163)) (node (node (lf 120409073885339) (lf 1116978477548601372) (lf 120409073885339) (lf 120409073885339)) (node (lf 4899528773) (lf 1116994970223034426) (lf 4899528773) (lf 4899528773)) (node (lf 1007735) (lf 8191120057635816423436) (lf 1007735) (lf 1007735)) (lf 85771235524636)) (node (node (lf 10847144912193109417990) (lf 12885606464) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 1117015860944044116) (lf 5436465223) (lf 5436465223)) (node (lf 1941693) (lf 7674755346455666966554) (lf 1941693) (lf 1941693)) (lf 918828887084204043))))))
set_option maxRecDepth 524288 in
private def p23600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d76020805f1eb91a6e34d86849faf0aa470a4fd38ac20fba79ec04101e6017479e413d836a016414f813c9e4b3c9470e4175810a05d2792ce071fa63c927eac04902593c967928de69f030534154437980c60de2792c25900b2021470482b7039e0854343872b0cf63c920bac1750cc708547c086629fa70a7c6e346c18dfe1b02775c0451dd501de02180768cbf1ce432f4fd1810603a41168039012d3f3e1258fcd81ea0a0a7e5c02706b53f2604681c11f793f1e0e9826b1e753f160e981f29f87032c06784de9e673ccc10a4fc180ba011403d46518ca203127aec15b1eb9198602c86609f7f03f420480e29f7b03f420580e29f77254c172896880ef055c03b4fb984c20a0a7dbc25f060d3ed636a86388e4f1c9c36886cf061d3ece12a8f249f63023c12d80e29e7f031479f813e9f5f03d4030825d01c53eb606780e105013eae20584de8cff0a7c33f420980c208227d4c02f01353e9e06782829f4b3d643434fa187fa01541968fa09f4701547d0c38706cd193e062864f1eb201b27cfc0cb01ba0a02325c64b018907d60fa81fa9e8b0b8c4e64f2f80aa3cba038c05500e13cbe01980688cff01547a286ff0cfe07e400380031e5d3d1602a86410cba3d1235fc71b0d7d3e76112827c8cc304140d98087056e0a7c0b7813d0cb219827cdc6ff0d153e660ea82488dbf041c0a1414780be051a361c6c30dbd3e5e18a82829f2b012c11b81d503d93e4e32680c49f2303d413e4f8f80aa039c04b806b1f1b3d64323413d820a04f27c5c447097612427c4c4bb18593c7e0308f1e9f0f097c1814f7f81ba3dfa108c08704213dbe2d58f6e9f0b0b8c1854f838e9e1ad63a086b49f031c6c3444f7f81960a0a1b8c06308120cc41b84f7d809e04ca7bdc68b0dfe192211dc0f5047609f27a6c08b01ea08ec7a64f798e621b227bbc23b0501080e12e82029eeb17447a0c5ed0e5e1d0439f40d78196035c7a04f7380be3dc608381469e3f097478f4f6f8b6e17427b6c74f0deb1d0437a4f6b8cb21a1a398c7330e61194e32980c49dcf16c414582988d071a0c77382768c17170425f860a9ed30a2c14b4f678a4a3a6a7b2c28d05ce0af23a5c74d0e963c5a7b1c40d01c518ae079862a8287017c0e181429ec3084c799c0c51e661a127afc7390d053d7607980769eb71cac33d4f598e5618f27aac0591ea91ace3a686b29eaf16c414b8f150ba13d5601880688c8b1cec3224e9f8b2217b474f87289ea718dc3054f518b5618dc78b4f4f9d261c1a795c5911e561c1a7a6c04b01593d2e0438059039e3d1c10986dd8cf219de39d86848c6301647a3462b8116010405640058cee19fc31586310c721b740024f498c9e0312002c00500d91b6639586d89e8f073c0fd4f4580d2000409e4f43808a3afa34dc73b0d353d0602180768cb31cac32c4f3f8cb21cac327469f8c621a7a002c00506cd195e39c86569e7b053403b4f2380d2031479186389e7701841014f398e36198a796cf2d0ced3cde39c86769e6b017403b46d58e721b52799c73b0c99062e046818a9e630c1c12f83248cfb032c13e465b8cb61c6c33e4f2f827a01a432b8f2d8e7218e232ac73b0ca93cae3a687289e5318c433f4f27808201da0fac67f018a18c432941ef83de004c0fa418d811a0632792c1cf03f10636087818c8d3309dc06286991e471ce43254f2180c209a478fc1d3040501f602e807c8e4715e431ac6350e453c76031833106e93ac60238eb09e37182431bc74b0c6e1cf639e85ec9d2b02340c643018b6e3a5217fc30101ba0bfa77bc2db1ded3c6605083f89e2f16dc7844f158e5e1a8e3a086a28c671cc431986c906153c4e137830a9e23038426e47018bda1394380873e9e1f3b340154f0d809607c2785c5c30c151ab63a686ac8e031d043804f098bca182a352c6a5061a18cc3644f078e961d343504f0585323b3e2f68ecf0d493c0e09d82a28de71bcc3a686649e03013c0f84eff8df61c1435d4efd8e9a1bca77dc6330d620a8a377c74d0ddd3be639986a49def12dc05081aa9deb0b6c3014ef384ca088a38ec55d095e0f241f7443d8bca181c2bb874b0e9a1c7221ac435019e10f2778c011004e0d5a777c1d703aa0b42776c2f305993bae02e80f900ed13a619c84e88bc718842f14ee99dbe35341c48d489dcf1ce434c4ee585aa0b42771c61f1dc30b643014edf87320e146a54edd80c60dc276dc71b0cb53b660e2814a9daf035406d802a9dab1544769c5ad0a1a3b462f6870b1d9f1ccc3a14ecd83ae07642d34ecb80c6103c1b84ec98832038a086c10d08993b1e25983f49d8b188c2f14ec38b9a1782760c027026904be083812e9d7f01741d9807a9d7b16cc2f14ebb8b66172c2ef4eb9881610ea75bc05d01f201ea75ac05d076201ea759c2610add13a6048840f079d136627484e70c05135626c80df09a93aae2048eaa9d63017407d83af00f53abe02e840907520dca756c40907520dc2755c3a908753aa62f6830b0e7e1d043634ea7896e0b743014ea5896e180a751c48f1d4317b43798e9f8e9a1cf274ec1db04453a6e2d585d10a121cbc384c7410e113a662f686930e4a1d1274bc42b0866038a74ac5d10c121cb4749c74d0e953a462d0859d0a3e09ac1014e8f8aaa09cc2bd4e8d8bd20a3417082ba8417076c131820a9d17179c25d8447091d) (q (ReplayFast.packedGroup 6 0x3e946e34125806e381c06281251c2a1114701804b01da073c02c824f010e1b7c6e381b303f208940d180cb01ee38ac1cd817100e218e47af85110429068e36f8dc7020a06cc02c8087015a02c40c781a10346069c0e38e2d08aa04fc76d863f0ca201a420080351c560fac71341a7995e016404381711c560fb430183170c2105c608281b3073601c431c86570cbe192c09f817107f6069a0fcc1cf00b2021c39582130a1e1a1c33b8f591f2601c41fd837b07160ddc71441a789821224716861709bd049601b84451c06012c6588cad01da381c0e78059049e021c0628daf0206069c01886390c763cdc7af86290caa07e43188213042a13f42e3822505720494288c2b5031e05ac056864b019a032c07b83071c56100430b8e2c84eb3d64036412786620dca092c12504ea049a222c0ed049e089c0e642759eaa11142c886a0806f381c0e78087006e053413a8d71045203a433d83091fad09d601b8f3d1a5d00f676c8686806f00dc074803d1ae102e61948366807b00dc07880b901ca381c6978e2b007a380c28882750e5514467928e2f0a221a0a01ec1cf049e021c11382130d0e385432c8059040605740ad8daf1b8e040c01e813f0c5a115c1938ead1c51194e2048378848f157c12240379c0e073c12780870ca635c46978229042619ec7cd83090c9200dc7b28fd6806f35c43458daf006e025a121c2470bfe090a329c6531a5e080c7b2c15d1c29194e70380c51a5e01040798daf196232b416f82031eca380c329862b016212dc0d485ff03da07642a6465385be32b46588daf1eca380c0e780f300ba022c02c824f010e089410986771f36194c02c80870362071c7c98e2d0802101471586839c520ea47e046538d06194c0d98dc702b638527b2c1cf049e089c01e8f711eca084a7efc5510dc53f7616d81a89fb30cc41d183589f7f15743014fb38c2e09b41824fa99da2142a7d2c1c302913e8e1988358839b073401982131f4a01a27c7c55f04913e2e01c81cd1ef7025c7bd82129ee3021c11381cd0cf53d96343867303d615447a9c5ed1ea31b3c1864f4b866e0cd42d3461184da18441824ebb8c363aea793c6370c0d3c2e0218f349d83064476040d781ae0512774c6e70e853b7e08381449db33d6c7b44ec18206198a33dc24f0cf51d3600a8ec083eb01640fa47498bca3d4a002c05b0009198e12b86628e8f17947a8474581063e3a180c5e506011d062908ee88e7f03e4793473b80c63efa39cc3ff1f451cce0418fa88e5709547a547258bd23d9238dc5e51e151c661cd8ede8e2f017c76c406d80aa01b2034c05500d101be02a806e80d7015403544978bce125a249c5e70925123e2f3848e8a1716b4285416f810a05ba0fcc05903f1026e041809a8427021c1094171810a05c21b4c05b06d10d9e02d8366812f020c04b436580b60d921b5c05b06d505ce042817283fb01640fe420180b208020fdc05903f507fe02c81fe8283015c0a0413f80ae04fa04cc08301310a6e2d8829a853316c414c429d8b620a72228c5af08a10a5e2d88296842b021c10a45d18b561742303c5e50c0d0aee2f482ba892b179c24a44918bce1242160c5e905810afe2f482be857b17a415e46098bca1822306c5e50c1914362d6850c8a0f16b428345098b5a142203bc05f00ed1c2e39987168d631ccc35847058e661c2a371c7410e7d1b463a086e28d1f1d0434746678e82199a316c72b0c5919ce39586728c971ce432546298e7218a2367c6d10d9d1af636886bc8d571b4435546978da21a5a337c6d10cdd1c0e38287028df71c1437d46ed8e0a1bb2373c7050dcd19b6382866c8e271c9438c46e58e4a1b92386c7250e1916463a685908dff1d3438946758dfe19d2378c71b0de11b4e39d86d28ce31cec33845ed8e9217b23a1c7470bd91cfe39f85ec8e531d142f6462f8e8617b22c8c7290b21002e317800a8c5b18b400546298c52002a7b4c0591f65080e07980411e69018603082029eab16c47b44f478bce3e2a305c5e50c153bce0478ef28bc716cc2f14ec38b663b0a762c5b31d893ab60318eac9d5703ec75543cf81220f3a05ac08b016902c604580b0840f0184103420580c20812111c08f04453a760478e9c8bb716cc2ed437380c60dca0a5c05f029501e602e807880ff017403f40af811602ba056c08b015902ce04580b2828b017c0a2407b80ba01ea2eec5b30bb917862d985e08bbf16cc2ef4189811a06220c3c08d030d0dd6031837486ef018c1bb46df82b21b7a765c3391d953d0e0228eb69e4b03ec7a1420b80c2082a349c61d0c051a161368f628d070fec13680e2818b031470e467b8d06084a326c14d1ee5031670680c51c1118f6280802a825f1c9434940c5825e3c9431e8e071bce017c0628daf02b2385231ece071bce017c0628f711b5d03161298087039e0adc10a86850e761934343872b0cf618f431681b500b2040c69780ed006203147a3800b00da0fec287832706be0dec1b98e28834f03b47aa414980be0522097ce0d1e4a381c0978e08834b069c30081a4825f3f646f3812f1c293f6e08081070cc61a2e6b881911b5d04be0e7812f045235c2097c15b04a635c4074868b032204bc0218dae8d17021c15b82150d161bfc32486630002025a097c18f1ae206440978dae9fb33d7470a4663810e06d415b866302dd) (ReplayFast.packedGroup 6 0x1b9437c463d85160b02316c0890106107c1ed462b810a020c0c9462988861252279c4b71dee0b6c071808b035513b62ff860107dd130625784a886e701340574361809e07ca1afc6450dad0cf607780e701da360219dc32d071a0c9e1b382eb9f6a01b213ec03501da0e5c036421581d20f5c01d809a839b12d40d74171808202ba0b7c08d099a132407180190311040e2b083f6820313cc2f984ec81d703e4072c0471d69019e075803b07b2026a01ec1870316045c25140018002382201bc0490265000600080371c0e0404072816f01de019c0738e2b1ae238546f38255039e0534081803d1ee6371a01ec03d034e387201ec255039e0adc14f803c8207379c0a683271b5e040c70e81431d9200440888ee505a20b5c05641038206053415b8663042a063c08e86871e9a19cc70181e9044a02b4008814682df379c0808e07000200dc0b781711a720404072833b000105be0e78d2f1c2a053402e80e50e7e1a2c717816e820304046f341a3806601b2080c0370002381c08081cc82eb140c31e417388161372080c1010c9a068a080c059039e09540808f811c29040670a8327029a0c2418a865f1c3a09f415b80070202085406e81c50d123ce435f82eb02ea18141fd80fd0cbe36fc26281730dbe157c2ae818f01661a2a13ec309064e053432f8e1d056e001c0808215038a1a2435f82eb04fa05d60818175098a38b213ec27d1b79040602f800707f6051400f801102023f6c33180f5031e038c13c80ac864f371c0a78dae84fb10046df41cd9a5e381c00080371bce053407c8f0b029a3bac12a81cf064e053477580f900ba1cfc34581cd1c5e09f219dc14d1e150c9e79e868b1b0e18a471e427d9b1e18a471f41cd8cc60d8408186291aa101be19e833b0b4d001e0438257056e3cca000ce091bce000400380e71ae2000400380ef006e073403780011c0e073c05d8e1d056e08543438659027a371c0838e1502b23f540d082cf11ad01be0008007006e01bc07781cd9c5638540d3c25f062a08ea093cf4b06ad01be000800701de381c0e780b70176016470e8daf1c560adc0818031042a1a1c7ac8f5b0c5a0c9c037863106f60d7c2878e2900ef10241b940079bce000401b80071c2a097c0728f96800f00047038037024e001c70e8d2f034e03943308648800f00dc7038001024e05c469c80bb01ca3ab40c78077000d05c60d38d2e824f381c0e78001017600dc093816f9b5e040c3318e1c824f073c3458e1d056e08543438659027a371c75f8d2e800f073c00381cf1a82349415b813d1ed6085201ec03d0429001e6c3862b044a084c3438e67000e3742000ce091c0e00dc0b78001024e07340b88d62847703f41414171805e01a431c8df9039e09547af8213044a097c18a867d02e107360938df901ea097c18a823b1bde097c12a8f9d0399049e09381b70362097c12a81cf04fa35c4716802f00d218e47af8215056a185c183427d824e03d404581b7036236e4716805f0ca1049e6d98e15039e09540938213044a085415a825f062a130413e4db39b6638526e5c05f0386038a6d9cdb30c7209540e78f5f0426089407a825f062a09f26d9c0f504be3cbc7e683151eee38f233bc02f00d100060008de6813301ac7c6809886c335d47608db28003197c703816f04aa073c0008127042a0adc70e412784aa021c02c86870cee3d647ad8f9300d201c431883fb006a00bc1bd83610a1e36440938d92800300dc703816f000238726cfc55d0a99000612a81cf010e016415b8001042a063c34386771e9a3d647ad8f931e5e01a4038863107f600d41bd83610a1e390c0938e4682df00dc6cf816e834f03e40d34d9f9b3e372a76cc0111e693b260e1825f062a0bf275fcebf1c29069e02181a69b9738bc70a4db98366371a0b7c03702de367e07c8d2e82df379c703803702de3ab46978e1d04aa18a40e78ec10cc2367c03b8db91b66056c7754d9f9b3e372c775815d1ba13ab60498255039e1a2c6978e1d056e08543438659027a01dc6e3423d84c20a020b7c16f1a5e381c0e7823d1c0e00dc70e81cf0cc619840818ead1d7e01dc6dc4ebf80ba056c39f4ead9b3e3afc6e8423d9b1e198c33081031aae01dc6a8416f806e381c7568d2f04aa073c11e816f1b1d08f632f818f04aa073c04380590c56089410986771f2608f41414ebf80ba057439f423d839e09540c7862b044a084c34486bf047a197c1848e1d07f6095415b82eb0c0a1b7a756c261006d197e0da8e1c82df1a2c15b8077042a355c34380078cb204f2000c0070c7201a400080030cc5001e15b82570cbe3d7c0b78007042905be15b81b502dd38be18a8e2784be0a0a706c2f101c532c612f81c71f791b7e2b7868589fe1532341c32906c919ee0e386508caf041c0a546558386017c342464b8832192a20ac41506f119461368ec88c97185c0fc464980ee3742314c22b1f15144601780e71ef513f614582ba8983032c17e444581f63afa18bc02903e5090628c8378847f090411f860285730cc476e40379c1a382401b8de683f309b42b741a782ba3cd2092c1c709ad031613682fc806f381c0e7824f010e031416f803701da04946568cb11ae208a4109867b1f36192439985531ea505c60e78f5f042a0ad417e41259c2a031401b812502e236bc36f81a382a6371a0b8c14d029e))) (q (ReplayFast.packedGroup 6 0x34c048808b011e0084046854d09ee13fc10280010ec2156c04a862f1d3e357c382848d111222b4296834b0a0d1d863b0886f1d3e110c43a477b8bfa0a342de85ab0bd20244047888d0ef612bc45484430a9a22dc27b85591d3d1dee096879910f20254446808b0046003c45b835b069636120f8c31103e221123b8c1e51ea91d762ac879c89e712dc1fa41f1851a16ac2f480d501a6034400b808b011a069427981190eba0a6435585ed0ab61d820f6c47508d2221200fc12d100607b43bd801f001e1fdc09a81231b4d07b61888475101904b67f5812d0fda07b43da81f10ee11dfe1fb83f5085a0d623b8c80308c6201a0f8c7b10eda034c0108f3b062a022c0468771034a07c43bb477182323e6c06a80d301a2005c046831109e637847c587da83e31f546b582b703e11db6045808f1fae090a3b4c5090ec71c34353475985120a6218dc08b011a06920f6c1ed0f690c4616d8f7883db04b43f6875903da1d8a115c5ab05ce0c020f6c0d3044a031c14081ec832b06542f641f1811a37046b541ed83e218042f9812d0fda034c010822501a2003c191830703da17cc3008759064617f41128091011e02346ed854d0c2e1684255876d063612cc7bd816d1f8108a67678f5483e304b43f6875903e20c4411582288ec71ddc7cd87d48457089406980c71bb60a041158091011e0354069876d063615743b8861f0dbd0c6e3c4816d10e908ae06a80d10122023425384dd0c3e185c1914229844a003c010831b0ec607b611581ed04510c6e0698225018e022c047808d1ab6376c6f5822d050237c2188c08b011e023418d877f06223564115c08b011a08ac1138d5c86230c443bb8f9b0ed21f523bfc31106361ddc112800f004207b4114877f1f361da615b8d6a83e304b43f687590eee0894007802103e207b418d8311025a1fb43ac8f9b0faa35ac15b82290f5607943f041f18c4a04b43f687590ee2208c3bb822501a6031c00780210aba07c414087690f85208e09687ed0eb218943b8822501a60344063800f004215740f8828106460c1c40f876d10e9207e048808d0992129a3eac08f1fc21f540c88da48fab022c0478d668eff023c700477181220234301859709521ddc3ea808d02da324a3b6c7d50eee1da6045808f011a05b404a82291aba089c6ad4763844a3dda3b0c55910f91d6616d80d501a6034400b808b011a3de40d284f302321d7477386ab1f0217a42d587588ebb20a423a881e825b0a9c6f6812c8eb3156c2f6412d854e1d6409687631072119441e47598eb21d743b081230ed11d7608f811d103d1d663ac877f02421e32096c75d003e0a9c007812d1fd6023c046876910a6207c14682990d421ab444285c90276209c151475d8eee1ed400f82a7001e04b406980211e763fac3ae876d051a023c046882305321a843b8882702760a7c44c816d1b41209e6cd82b71b2d208e0468827104605b409d8d968ee30a3435686b3057a05b444c876f8b923c0a3b6c28d011a1d843b7829902da1a846cb8da10d660a7c15e475d803e0a9c007812d01a6031c79a8feb01a202440468771094e1db426483070eba119445282e71b3a054c68f4771895a1db63b6877108ca22723b6c45f08ee1db26f6c08b003e003c0468133034935666ad822d1be108a6045808f011a35646f582291bd9376e007802103d937066ed829f1b813fae068801f0295376e0468dda9fd31ca431a85769fcf0b64045800f011e00847f2c1f304951c8e39187289fc71ca438685069fc3023c0468ddc908322cc17388409fb7092406980c705050cee201833a9faf003c01081f29bc3154c2a8887c9b5317a43714d6b811602346f08da9032235aa77dcefb0ea13f562a987429ecb1aac7b24fc18f3211d43c64f9d85163c123a3c4b905ce1d1a7cdc01f001e04d27cbc4bd09213e4e017806b1f1a1cca7c5c28d0b5617a423a8f05103d3e0643c847510dd3dee444847511513de6045808d096a06aa7bbc0d3018e0a027b8c60106493dae38486e30b0e14227b2c7370ba13d265198a1d068e283a0efc1dd03be169a79fc4dd1e7b032c21c4f3981fa10e2799c25903763d220f4c1cb03d13cbe0248f0b81ea08d40584ef78b7e1822764c41706ed3b0612d82809d7f1544701474b8e961cb275ac2731d513ab62bc8e678c6a1cd2723cf6d0921390e15485de85d70ffc1c382eb06d5025e7c680969c7f023c13280e29c7b045474a4e2f80ae3cfa34dc27b05b2158405182488423093c13b869b042138b60de8285821e052a13fc285019a09fa715cef90d9138a625b80ab035d38764e48e158a5a2712704c32503863eda703c325196213d2701c4f90a111bfe37f87069bf312d427741378c46180a098c137002204c26f7c5510e79374617185ed0d7a0afa6e3c5af0e5136fe20c856e9b7b03dc21c41958cde06521aec5b10e510d561aa801506b936e639486350af536ce07b80b09b5f0a2435582969b031bb43a14d7186960f7224bc4c3092d354617182be9a83020c04386729a7317942a9862e9a5f154c31646b78d6e3be47734d25843a3b9239fc52d0ba11be625783c909451b5e25e84928583163c16046bf84ca0c0a345c41f0aa60f6a344c2d50c0519f67bc830c8ce709cc117466382460652330c6b30cc9197e37d84948cb31cf414586b30581193610e82ca8c93) (q (ReplayFast.packedGroup 6 0x1a5c6d24d8d9ac217f42f8854f0112020c6ed8d8d0b62153c04480870dca1ca429f854119c5379604180870ffa365c4344ddb8abe35841e8854f1116107c31686e90dca1a5c6ed8d9c9bc317942f388b09bb715040448083010e14fc2b48e571b7a35f26cec5b10e5217946ce4da58abe36926e0c5b10bd21ca26d2c5b10a9e1ca42f48d9a9b43167c1654d9d8106021c4098d971181366e041808710b21fec6cbc1e5046136462af880e9b1b0f6c20d84f0911735842a780890106021c2af880b116a079411886950dce0f741a5888a9af313244044d6f8e6217426b3cd67116935866b0855d10f5359e26488aa9ac335843d285610f8135862a780870106079411886911df21a5c2d882970b1617b26afc41b09e935762e086069ab309741044d55804a00440f9420783a6081a6a5c5a30a3d00160768004864f052432b8166800b0c9c00241258832049269dc61d0c31349e0278134829f053c6944d1981fa0402618c52f1a3120f6297852b0a6230c23a0c83d0e81348e07c82828e3320f438c8d4c907b0e2c41e4d1f942e34662988a58941b0d2c1a48a0c97a7148c297852d17a52f3e5e88529179d1e6608b87988ca30174079865082e303cc0b84bb3860e0c1416982d0974714641ba48c5837e0a12461c51b041122fe208849f09b522f6492893b03ca249a45cc8b9173a118c5d948b988be11a45d148b7843a0912459c61f064122be02680ac915b1194235847117fd22a62ab8506914b12dc0d741f5839607d244ec5510a19226679481fa912f127c0c44891846a0a0233fc273061d06e607381b8872f0e5c68241b9837219fa446c5510bd9222625783f4813708b404d488585ca3bda43fc6ab053921f62e88f15053121e61c483931a85200e1c5839b1ce918c61ca839f1d090076401838b0039018e12a8630803b200c1ca8063003a389243ac5b71ede1cb474986068e971d2c7b7486f9a6e0e1469d48539a960dfc6a34803803a018c02e8d2d00be01741bf88031a4521162e585da803b0dec00e48418b0a0a6241ec39b073e3a2233fc2590cfd007600e800d06b120e66f281911add20be2b080ab07f120a616b8302904f1a8c14b48239a3a34640c88d26903f07942ac850c90230064006814d02661fda193c00900060c9a3dac2d70f690d3e1a786d30c75203675f88078ec60a5a3ebc7cd0fae117c3e2480388ae1f323fbc05f029e0174694414f9b4e053c6e247e58032003409947e185ca1c6c3edc30b0fab1b3c3ab47c385ba38a23dac4b102fe06a23d1c2d306451e7e25886028f3b17ec7f241f584a207d2002c00503f51bae16a82cc884b0d9c06181fa84eb109413a86ea80f3010407980788f33127474a479585ae3a920a0c1b3020a05021a0c3410b4d032606480c706660144015479180a20d6a3c6c11302951e26079807a8eff10c4278477b85ba06ac0e681091d29064e37981928ee30b4c30147618c4a3b82329c3bb0ca60efa39fc04300f90a6e2c6829a8e4312d427846858bfe17c419145dd87920fda246c6e70e1d10fe16e8561015609221fec0111f950f7e172830c816b013405a431f8122023c342423d863e09bc2bc42298b6208a200fc01f00020b64048808b011e157c2a687e10492092c27b855104de078c2bc8509025b1c14390401f803e04b429487e4825b14840968ec50fd9007e00f85cd03da1fb200fc01f03db14b43f0401f825a14843f686230bb900063da812d003e189400085df01aa034c2e685cb0add000600f83110f62000409688110f3e07b40f8c4b3091907b6045808d10fe02540f881ed115d07c645f887f01a603440458023001e12b440f889306b60c1c462834b05ce36320f6c16d1abd007e000801f10221ec414685e9112616bc0f681f10aaa0244047855d0a9a13dc27f8e9f0b8e230a107c82f02461e7a0f8c091011a10fc22184c1115d07b606a80c7087204b4000801f117221fc4498023001e107c45f835b069639ba00fc01f05b6188c09680d301a2177c2e5820e803f08f43c8801f047a04b40f880d501a2023444c84d707f9007e09683df003e07b21efc23d0e7e0f7a3a3c4f90b5a3a7a39fc5cb1132227425e88a48843024404684b1094d08f621082db025a188c063823d064910863d8812d01aa034c068808d03e2135c1ef85cb060e10846fd8e6905ce21040b687a28843108445484bf1165108625d84c311790ff60b68dfa87bf04b40f6420580423cea0f8c623025a007c2ef41ed8c46177a00fc0d501a20244046859d0b9613742554001800220e4231883c8003007c0f685ab0bd2000445b85590bda1aac3b888288003007c0f6812d03e208143bb809101160234000848d112221bc2ac80951abe05b4444881f094e1d1c44b416b885a13d2000c01f03da04b40f882050eee16f42d585e9091a00042a785ff0dc61cbc0b5873f10f905ae011800f091a0d6c312812d01a60344045808d012a357c0b6816b103e083e183832082d702542d585e90e861b9c048808f1fd6022c040808d115a0d2c6bc8d5507be36446b0847d08c6083c08283fd084205ac71740018122023c046854d0b4212a4000475d9d261822246c0910116008c007855d0efd081600f81ed025a07c43bd84b3095a17f414685bd0b5617a40008091011e1d743c687950886153427b8e9e80030a342f485bd0b56) (ReplayFast.packedGroup 6 0x229282fc705111541760f289b0a02b079480a458383ca2eea248c5830921414637186c70cfd3c1e2e085c314f1390e7838fec956b17042e18ab48e4f1c9c2bd4bc59c560a6226bc41109ad10be213842e8ed30a5c290876897770a243bd49138c36172c7214037835200dc0d5490b92262eec235890a921f41445e28465121d1b2e31a86caa0b7148434b50598832135a82bc273140141561398722a0a73bf4248505188c211ec48e491388ce1204489504f897e37aa826c2730af1412e0128029089941264d482731405411e0e9851e9fe711d47f95045819e1372306c6e30e9e1832821c7350e26145a820c2891e093e5e25c861897c3118c5f04bc988863e5a5e0c2890b7a0a82285c08d002e40ea23fc50b179211fc5e0503f80ba05925e6d0390595142e81f850b179940fe5f68bff08da2ef25e6cbcd08c2304a5e0cbf108ce2f02577c46915dd40f62de85bb156940ee16682cf011e40e2710c08d011e0b3a70fce2109c6387a81cc28f052200aa0d6c08d011606b2782c5b11e0940de2a385a6a06b187c17986189abb130c6ae50338a3e105c76e47db9d4a0b943ed4f15888e3c52818c6e30d8e0c3a769c1e51da540be0f2852d0b6e40ba7fec2d30a92187c7fe502f9ede209e74d872f0b1a209a403c585100d40b62ab8742a05716c4334866f1df217b4814c58b05313bb625e8eeca04f0b94305502583ca26a214dcef90535408e0f289aea043130c25e8c12a03f07944d3501d87320e4c1c48e82a037168c16550198ed20a726d7c5b11b5d405e1728ea8a02b3be47f650138b621b8a808c447152d18ce31985d0a01f111c5f8500d8ab21b8a805c601096a062416850098882303a803c1e513393c6625b8f18a00b16bc3714ea18b5e3a82801c4c3182140062318c1491fb047c47e4fff83120c141674ffd85e636827fdc01300c13fe625f86069fef060c17d84a50b3a18627b3c4f90b723d9a2e3c2890b8e1642789c2df1e253afe75f8bfc9feb1d8c14e4ff388d22b8a285c46308f22f12246c3dd091a142a7f8c463168514962dc85249fdf07947f6c289052d153e25882d70a9d0d0619f834090ff21fc2f64feb88c611d46084fe582fe06aa7f0c5970c0536be6d785ec9f97012c0574bd588d22f527e0c2e51ea53ece1378244917322e45d34e2985ca38a27cec34b02461d0c64c82990dda163c2284f9b81ee02ba7c5c1e3052d149629285d099331aa435586ed0bda16242284c2b9932114260ccc1918553e061da804707793d467a887569b43368430c4f7b859606fc0c44f3f9da21422799c0a904913ca6203843a9e2b130c2474f0381be0c12776c4bf181904de16c81369dd3186c6b04ee1837e0c0a767c0fb00f510be21780e29d8b16cc31086029d7f11a45f74c1988be3062752c5c305ca182274fc6fb0eaa181a74ec5e90b623e7273ac4510dda1c3a72bcee71e2a3dba717cf070c1138a635287589acf17946b348418dc618bc3978ef910821742700c6ed08a137c627c85230aa23f8a6c0cd8108a137b638f85769bd716fc30348cf82460484467490d88ee243223fc46908fe2eea3a0c1231bd51c663a087189bd71d64715830e9bcb130c7344dc1802a07ca193c32702c9369613d824c826f16cc09b4d9d885a13aa6cdc05307f136461a983f89b1b16ac2d78aea9af33be43ac4d678dc61cbc7b74d618b9618625e4c47308ea117c5e4490d88e6117c4864d5f88d2244a6a0c1d503e5338e7c18608996f138c65b4c998b1e0a6232cc5e90cb106562d78123032920362db85bd15791dee291880c84eb03bc13a41b5896a1dea003c1b5000d1e762fb879c992f16fc28a4c6780b23cca45bc40b1e7d0bae07782ea82df07040b746518116194204dc55f116d00e601c809a8c630e2c31845dd895e17720f4c03303d1125e2238496918705741544745805e1d12180c5ab060118b6258862c84bb097446148bf838222fa44bc1c1112d20be25b882e9117148c75f484585ca1c6a3ccc1c71f651cce07387328f130b4c77646e983821e6234bc61b10891a3602087888c7b098c74e462d82fe129a2a7c17f094a16941684493810a021c31e43db8832099c07142318f5235842a780890106021c2af868d0bce0f6c40488ab110e07941a582310d2e0f721edc7a91b1a1a3464b85e90bca157c2498d6107a217fc2f880890106021c24f862d19c6319c1ed80b31b4a03d416383228d2f1a5c374462d9ac2153c0bf8c991b4a18b4445468d8f5216c42a78ee907b7153c2f885fd0f52358404180890c5a0f6a249cd610b62153c04480831bca157c24985ed0e521a5c3728d4107ba366c6c844938a9e35846f284930abe1a344458089010617942f38d5f07ba359c460834b1129359e2648deb1acd357e37486e50d2e36746a08d788d1b18b4374866f0d2e18ac6a0877887b70f6c6af888a8927157c6f28d610b62153c0448083092635046c8868d0e521b941ee8d9b86962002346c54f0bce17a464b880902fe366a249c4b91ac216c42a780850112020c34686950d2e04bc77e86e70bda3704249862d07ba17944458c97193222ac6f5c34b110d3266264817f10b5325e0428089010e32642a18c969bcb12e46b085b10a9e0214044855f1bca1a3434a812f1dfa1b9c249862d10ca222c264886b1bb717943944d8d9b1a1ea26d2c6e90dca)))) (q (q (ReplayFast.packedGroup 6 0x26c125912581ea02ba88ecc5d223a3452891c41303f144867c6873295bf2b7c5755111870e0e4488840018b3217ec2fb808f011642b41248000a23f048c4945111a222343a88ec3871a1d2bf6296852915f92b7e1a58adea213143c29b4f6581de03b467941fd839607f2654c5bd1eca3fb2593cb27137d0c5e029831706b12c9e88481191952058488e8e2d164d40968128a4ea23b28b40918934a237163414b510b86460aaa654d10b145a113c65451198b6614f2654c5f90bde16cc65c8ca907623ac427a847ea22f01140f981d503de17ec2fb868d1e86092288ac44f146d444e2a8880686cb3ed41b251078ab2441a795cf2b0a0d444668480531f45443e0e58cb784a207ea659ccb7196544361f2835a86e70fac1b94c0989f23f8a034c0ef00d12ffe2fc85ef038e13ba33ec5bd0cf9263e4c7812317fd25fe2968bbe929f25fc090894e912730142918c08841f14a42968c02835b04642fc85fb0b6606b41078892a21716cc521852d147d247e23e891ea21316cc46f8a2d08fa290a360c44f145919762fc85ef086613d2176c65d053e1b041764d0d88ae11546864fb385c23a34185820d1f65441e0f28806a20b179c317462d879218b2854c1c1215117fe2fe85ff0355006e01480210036004c16b8bcc932314b44c850b7895a12d40c44ddf8bfa18041244bb9808242da44bc55f043a0b3c16585a3022a225c2a64b679bbe35a221ec5230b7e10f2593c5fb0bf206a21a7cbb916ce0b9c593432b806a0cac1eb834f0c0f039c036437788120dda248c4bd1d263bf424886069bc7187c85e8618868f0d1c45447d58faa0f7a6b6cde3032235b2881c01500f5377e0c88ddea20343f452c852314b943fe52c90231391399e733857aa1fb14b42948a56840b0814071413f806601aa082c105027d43ee16d81aaa1f3077c11150f7837e0b1c01e50f589120622879c1df1de50d9e1d08370865b0cb42018366a1e300bc03550ef8196037c21b428d851a0af2876c1c1030d43ae0e28148a1d3021c0428d5a9e9700a40138f4aa1cf3ac427a50e5808a07ca79dc2dd0abe426a131c62109e9076e0ed82631e75035e08380d6a1c7010c099440f881e0ce41bc405984c23e9c759405780ae016415250e18792130286fc4ad09921292413c26b0411201e4138581100d209e41385d0882310441e7502f8aaa40ba11ec2df0e3e08f286ec3cd09450ba60dd82e90d313d3e77b8f4f1115436e28e83ba9acf16ac6b3469981e2100434c4dbd80a630821f1c3e31b79436631085da800b094400242cd85ae0b342cc87958aba1e52327c0550c9d0d96201832d06c902661ca83d701313e5e16f8f96a1af03b40364efb8b823bec30550d58b4a0b32869c7d5201143460b68f46a19f048c3ac50cd9ffa128a81fc05f207d0aee35a82ba9da33b444544e679cce17422c8c5e905161642865c28d05c20a82326c2d50c9936762598d9ca0e712cc839508189624202864c6250e4119460e3865081370b5404d403981d200e22eec55d0bb940863108df89ac3186c6b04b87896240821f9c5e5170d0fc61f985fd07e101a61c8803500d5000e034800303f5431e0228f0ea01b16b48064f6b8b5a3daa862c27b04f2038a278c61d095a13c26b0c26d1ac1430e0918ee6a18301441ab50bf84ce41b41678115031119f633e85d0a17b0bdc17a80e28d0b0bd4130868489e313242784bc5978a402285dc4bd0e35369604f8da4a173011c03e450b85ae034406983050a1542de07980b0839b0b6c0e650b5897213ba859c1c7060540ee015817b207542c603d8160970f179c2f48b86a15f083427e50ad811a023c16850ab8bea06ba610c091184142a60e382cca14f0b8c15e50a582e6129a848c2e1157940860be9090828b1374253410f837a043c0a2500f837e3a52610c33300550cfe19f83ce981f408460784bf18411a9635282969b1b16c46c6500985c60c325fcd00f20122fe2851c17909492c261718b089e8b00c40354a0b93c627dc1708a0a8f7b1ef47a289cea14307140b247bd85ca0b9c4f2401d803a1ef284fc2e31e123e0c15f4ce3815613ca587c2e319c60afa32cc5b10cb1243617182e5161d242e486890a9e970a4c7a5509d96ba0b9c58e509b896a3b125a2c5b71689426625884a2a12f0b945584e439c863a9284ac5530bd9424e04f81aa836b038c04f81b4a123112c252508f85c626d26dcc5531b7142364df84631379422e4fe846313fd422623189d4a10f2abc1738abea0cf0b948334e0d85de3832842c177059d420e2af84b50ec1406616e809f04f609227c0c1e520312a3e29688f185ca0c02476c2ab02c512164768a8f090a23c2476c46d08e223b2477c8ef08c611f447848ef952e11c44774a8d951a11e42318a8e951b2a5c2368a8c9e6b0ef47c08f34a10305fc254507f819a032c182507d888228ea83dc25f060941e6172830aa0a7414c39e4b458b82170c5a250778b9a188483ac5330bb5391e2e084c3088e391c30350738c4205aa31bc2e50c6e3bda838c61d20df12d427a501188864042807c443201d41b617c8267059541ae218842901c5201e4038508a0d311a423a8a96967f16ec2de8b3e856305341585067897a2f247b6871aa0cb11d4519491d88fa118c48e5063a0a61a823b4c7690d2d41862e084470986391c78448a5814e) (q (ReplayFast.packedGroup 6 0xb9c4aa467781ce19da466c8cd129e047c08e8aea919b2464466812311f542468488ac8a2cf17a48a2c2e11ea543c617185e50e7a1d243598585214d43b6170828ca1d314b440350c785c60b844b350bf8b5e16c44de504d8aa2289218dc123063535e66bc866896c716f45994b5396c62d4a81dc1110cb53e4e1ea8f928c170b9c305471b85ce1c6a5a3c5bd0b6e2d1a805cb450b922d5a614cc0f185110162aa904c86d710141b54ff98b823fe21e2c3c521d9225e16a8896887b154421e4faf81da01c26d2c2db1b4934a61ce8d2897db03f45f64df98c4a37e2796c43302011a0e2598f2c8c9f0ffc327407b81f201ea303c0910d05142e0458fae82af039c87840d782ae035a017c02f0c0d0f8e20383e28047008c285477f89661dfa6cec6211b3906f604190e8831b06f40c6437381ee0dca7fbc5e51f813cce17c90be9e1f01748634e8385ae40ea64cc5af193112362ab848c9b2f15646cb4d49895a402a6a1c0ed0675142e007850a82d712cc0b544d389a63fda3bfc6250efd0dc6765837107e9135e0f781f303aa377a18cc49f09ad06ce0278f0e820b06cc082431386260c6430147d58faa0e2c1c2837f1a891f563ea8395071e35223eace830736350a2bdc26f083615ea358c6b105411e2625f87d4893b16942ce9035093a1e22164c56105923ccc81c5135897e44d275cceb90816032c26e51418aa64512703c625096a0b6c70391408d2712cc349516582da414a756cead0ba1458e2b08688a2c314cc761515f83ca1dea5f6c40d08752ef62b480e309a6378a48ac54d121f099c2b7490b9216243c5de891508de2fb27b0c0871ec14576028835883c308840f04ff59fea222a8adc4f9115145662de8f758b563dd26dcc41f1b7145564d1845f134918de2f286368e1b16c439485ed0e1a1aac8aa51578ab2079438486a322ab446c2844a0da2661684870482985c6182a092c26d038e185c09288290c2e071c136841909be05fc1834829835643ec4144125896212d40924345941a0d145124f4980de3b721a2cf49141a0d1450b4a0d941a3d22062c0c50c31454e2749151076d2e4617082e71721454620383ce9e7b037c79e514f835601240d4514d8c5e161c2834f9b80923e6a1bac06f06e92c7e4868b1e979f303c617483d907a2f3a8a5c4cb21453cb62c98f2c8447099c1115149858e1ba203ec04500f9451e2af821d05aa092a8a2c41f0aed450e2a98d669abf16c475448a9869622a2491c5871d3522b616e81a8890722b4491847d09062fb2491c8ad182622b423b8bf092431804190491d923a248c48c845f1241135e0e084d6923b357c48e89149abf11d46af51418c4a0b6c190513f8ac210da096c5510a4613e42bb812d0a0d44f616e817b05a208dc0d2513b8d5615542f642a38546115438d5139838e137289bc55f043a1532899c3c91b3d02b607b80ac99c7158467150ab85b60c8a5e9c5f321552f3e5e98bcea20715bc209854c9d8303d411a8ec0a06f05841544b9988d211d45cc4bb7806a0e445db4f2d8ac21d8233ac1db1e3e092a0f5c1cb00662edc0f586750c8107f60fe8ba380663cb2100c0fb04011a0e209868281730ffc1be80b886630cc45d14ffb886e12cc21d4eaf81fa3aba7b1c615206d3abe1308f628d0709846d3464f86fa1a0a1b5c45b06d503be077864e8cb7070c0a542018752440c7574141853e080432d81409e5b3cb40364da780ba03e407141ff9e5a07fa694c033176f03bc036407b9ff601ea5d1c3a317452e3616e809f035d2d9e5b38da697170b8c4f5434f869e2e341708b5496a72d4c5db82e117152d8e5b18b2505ce2d925b1c2e505c62c4a58ac34f05ca0b8c58a41539a52054c6e24b2396460b9c5b14d9982a605546cc48cf85aa233a48dc8cb1235428e25890a2a21b12dc1f74c89991233248868c7298af314c7538c56a21b115c593500780a60d6a7c9c0e71f253e8e02481349d4f01347534eb580a204d2753c333221931ee2d982b318f5231e46988dd0246231a6ecc5b31bb228c42318a529bb316cc22f8469146d36b65198a591b47118c51f4c8f88ae114c6474d0d88aa2c9a646cc8d18fe34345934379882e0de2588c463178d25462d982ab1a0123f60268fa2919f3b940df82ca9197233c47e895089b70b8c1728b10828b136c0a280e2830f04540c348c9919211844654b0985ca2c225d5cb3d16f20b845d24b8197022d1c1708baa9ad726dc8038a049acb011c03d41ed802600a41ac401783da005a6a5c1231e092f1625a86928fdb16dc78d47d58faa211200bc0170fd9051606a80d1012202340a24017802e035401183790a42173406a80d30122023c34b85db0be21b7a3f9c55f063d1eee2b08ea68f633bfc24a47ab8aaa3ad218dc28b1789005e00b87ec840b35946ec81911b45005e00b80d301a21eec3d8831b0eee081482d83050fe60b946b5431b8636081608c87b10f7614843d5828905321a8434b8e931d4a1fca00bc01f002e034406a80c701a61484102808f011a44c41798bb31a9644ca41cc8391b59352e2cf8d4aa26b0b9c3a4513381aa034c2b75131811e0234896512f811e023416a82cea25b0b4c167512b8506090a149c029004e0a4a876c0270892130487684a2a2530b5411a825f05a206fc07143c38ac209e4862906b07863b1a893c21d05aa) (ReplayFast.packedGroup 6 0x3bd6025804f035d32c625a86251de9300619084ef196213d25f0c0cd01c210e25d3c47517c12dd68c691ac96e32dc42348b74973b30042348bf297332e645d3846317390c0e0df8302a34b3f2c124491fa34a247c5f751b3a08a22ba616c4ad0c05307e6168c1ea3630b6c2588179229e02c487d4ecf82c605940218ece89471684251501fa03e2702822c0cb208946be25185f90b4d46b65168469146123e626e81c1095123de1229185049111f623e88f708e22b8a23ec46308fa23e28d5cdcb02c946a630e8d871d2f3a5c27a51a7895a13d427784cb1d2d46962388463122d3cb67e18f2c9c573d547158f84a343154c88250ef8c3a12d48388d871d2d433626383cb094541e62f28f1a9ccf0a2c6a5893a902312d431285b7102213d416f841b165609bc73350358ae21f6a73dd0b50e912f0e25984f4977f0b7405584b703552cae31290aa9623048c43e497fa2e22c445e18bbf12fe2e42588cb110a5a2caa703c55122b12e462a88d6696b312cc8774b2d8622381c6fc481190221d2a58cc27320f12c262b2856701c52bd657a8b1915ea2e445ac4af595ea0b845848b2c9cdf092476691849b1316b47f14d87899e13ba0c9c193092936160bb90c487ab36246c383d507a636126c3ce6d07b2361a6c4cd891cf60f5c737499f933e26e20dac4cd099e0bd40da457b8af620ba4cfc1e5133d3f3e16e90349e933f3c122410f821e06a2149c2931e91286650c8a0e893b12748664fbd9bf241c42678fbc8f4f13243d340b381ea02ca1edc1e31c05003600683da91670034459518f801a463a0d9c00d036545e600691789c0f00347034bbd801a2ef2164c00d059136f60068dbc9d5f00347575129801a44a21e1c00d0785051600681449bc700346f14bcd801a2f32862c00d218942f600690bc9d0700347414c21801a3082706c00d1c1941ae006906a836b00340da442f801a10ba81cc00d20713ec60068fb09c7f003471f467b801a19ea658c00d19613f260068fc89f7b00347de40e3801a038a74bc00d1d2d00ae006802a9d23003474850f78ab243da82dd05b1fd145c65078ad314313a3e8b88e8ea1ef079432750dd89921be201ec03d094d1c868778720a07f0c2c106826f087d2f1e5888bbe826f158409b4a199a3e2864595cbc70aa21eb48ac8b2aa06b1584055824a9657118c59550258aa23dd280dc5b91ee93b461a58df097a303dc21b4bc7978e118c5e84ea385aa4092740c21d203644da325c64b058e4382325d13309fe192a3d6c7ad0bca286a6ebc6f90c5a16845094bcb9796118c5e14ad5883213723d6c7ad0ed6285650a8a0f08be2842569c61b0b96176c2b18538942712bc1e4913321ee129a3fbc34b02591fa6006918f21ba00aa3b5c4ad0ed51f9625684c90b4215142514175801a05d23eecad508c62b4a3e2c273133d1b2e2578fbe8cff19fc36584048f5b179c5094771895e15743b847a7a06a167425690cc8ed713248c4475b8abe180a1afc5e71d45017e22d835e80bb00348be821d226e168c4678eae801b0174006876b054e1f1202ec05f00ba1f9202fc05d0eb61fdc157805d8fd21e9c3ee805f00ba1eb40b085bd05120464296887c96d314b48834811897237e23f7c3d3091d1f5e2f38f748fa312241e747cd81620692006c00d0f8b1d6c3e284650f9900762a8852d1ee90036006801c8f7f3a046eb40d985122da200cc2dd01561584126400d801a1eb43b5805f00ba0aac3d382890fae41dc810907302c203643df81190fde154c2648f050bce1f42006c05f00ba006400680db826a058206cc0db01b218142b747738aae13e4768476b8f8a20443b9903f08c61daa3b9d1a11022017c02e81650ee5468e2e685dea343007475d91a10a66036406d856ea343178c3eb519f8aa214b48cec5bd1d59410e27c9042a33713e42918506a1f3088416850258abe087469282cf0b32071c30886029be316b46f848b3a17a22ca6d8c5b90b7a277a6c0c54d04ce43e2551cc990532162c2c78d80953741a4551846315351cce1ea87329ae740944e141919ae606446d851998bea06a28cbcd1f1a0146562f785fb0649347e8ca852d1a3d46566188a18a3270e9478e4d63810602246b14b4785aa0b2a48ec5bb168d120e241891c9d03115422b8e80a323115c1af518f88961124015518d88c611d451e508ba11628228c5c9af04e628228c4c61d09dd461e2099136a30b012c0f94b8f8bca17a45c751838aae19628c0c1cf04aa084a8bfc06d005e00c46a7517d85aa08747c7464f8b62048c43f435f8c9e0d7c03343db811e0f6a0c3c1bf058a061a801c38700092bae06580df087523ee57588fb12e930b68018c2c9c63138c718505da0ba272a8bdc129034945e606a83cb0cf6129a8bbcc99053145d64ed89e108ea27526bdc087010635ea8b9c61f05e642aa7a8cf511ded375622984551ba922be1fa88af07dd45c620d84f0a2df0b7449f516d8aa61cf2561c5e70bd22b0a8b5c5ad0aa236a277fceff0dad45a6130823a96d316f443e48418b56210257acb0916d12bbe5778af49303104c1e7491b8116090a181c26d0605232e465891b1302047457650c7967e21f2831c16d20c63b9a4a9caad12a6048c5864b79959225d40918b789fb3259c0918b3c9f77014c7ec4aeb9f7623ee86388fb12f1253e7788eb491f7))) (q (q (ReplayFast.packedGroup 6 0x43f618890830b32165487e512ba26e461c1e750138aae404a890c97d1acd44362de8b3c95e711a45794da39b46272a87ec55f1b4a026c8a391871e6636126d1c5cf1c3a2e446d14d85843a3a0489684131b093f2613c84b505b208d40d590471f9237e2876c55f043a233c5849102a1bb420c2af82d91656026c122826517fe0c1a86dc2790c4a059c8d39153062a3a026d1ce1522862b6a5bdc92316f63dd256ecadd06962ba23b1cda30ec53ea62968a5a922314b44d5481f922211ac5f147639f5228e44d88a5b1456278c4e5834b1fde1d8c40f50a1a20e2bb253eca9d14de251c8678a7c9fdf26c452d8fef13954276219807501fd40be136832297972f1c5468bcb205e1f727e1c08d0122129a68ccfc31a312ea65d484f48b2311042c84f2d9eee0a048d38f2c8fdb16ac3f64ad98b7a2b6283ed03d1ee940a609188409933210464c9028a0bf17a45094da99b522b0282bc55313752a4e2a98555152525b62f4896c807b0f242579137122a106406f803c8cef448433b50558c020932826cbf3009a451a80ec1c101c5403682b89a69adf15fc6b748af8792245458f840d115d3ea62db85e51ede3dd43978fa9201a155c4d04fa99356156c5124f898a36436a7b4c08f0116031c069912a9e7f080c77582488dbb3da436e91809aeb0f641e98d74812b24fc5148095135d3ca62b190fc9e4f26848a089a897cb15ac2b480e29307154c5f2497d8aa641324bdc98312f6111c4be4f038b7645d276bc5550aa226aa744c44320f93a1e13c8e9698333064602460f879212bc30784a69307110c22089828ee70d2c3b94b6b96ea294c521845f146d2a0e2f385e9150522a62e88f750e5e179c2c385e9170a1c245b988a916d52d7e1da83bb080e2d7a742c5e70bd227b273ac42d22a136ae2aa90549adb41ac7634aa9a0be18ba284d15515510d8e1b185089a9b16b47d44b618bce17a45b04d479ada36aa6a2cf9b09e92e0e5f98049228d2dee2c08c0e8a2f13e428b4b71883224525a6c529169d28368768a0d1d19284e5b8846308ea2dea3f2c5e70bd22dcc23a8b82899313243f290dd1426466a591c5550aa22a2226dcb4d09b62c8a506c20d02d22832614c6e30bda1b1c35e8fb2976b0d2c73a88a89713452c0714b5b85960c1458dc2cb037e0b42555c5550aa22aaa54ac50315290c9e850832696172c2c17382e516b52c2e58582e316352e060b991b28dff3ca41fb44218842463c252435186a215741e3842d221914560708f028a1313e428a86ff0a112d7e07d8438969b2e245da82e116992c7e06680cf0add2a560ba80d3152924364868b808d63170c30486b10ea1243658f82e7121a2d7a613c5e51e4d2fee2f285e717f50db680e836d1d0e0e147424b498bca179c5a44a91984e155c2ac8a9086db0e3c1bf8e8886730ce41b68914984f2a742ad8bda97572eac5c5cb8b2139088e1118d9e8c6f154431b4be98aa615445f44c0f8b5a3cfa5c2c5e70bd22e125e7cf89184d2a562808ed70add23d61e38d9e90f315542a98551152912ee6078bcf185212ec60e485391ea0e7c1c983991a8918c6318887910a523d647a8395071e353247acd4707363a1a242c48511e9468e01383589447108c20e8a229eb3188c8d14e91881a10da725ceb32206140476b429f9cd2374c14f8e4a954f041c190400381da094413b869d1eb23d6c00148538c62214a47ac8f508de2a9a5d4c40b09dd21be2d0859d1d21200e401886e8277275409d8a2c973f2e7c2318ba8a38f24742e851c58ba20b2639787310e120b227edc08f01163f6a8e1c4b9020147062f49158a36f1a341264b11811e022c1254ad985122c4256bcad708ea2b625eccc0708c6306a3eec7dd08f211b45714bd597aa2f625e3d1b7178d19f6170867ca37f01e439f81ae959b4014566519b8b3a34ea8a6c82f1842338a2bdc57b003144f68838a768077039c01d4d878c3a361a2c8c5b10b21424e16c9092a01716ec80549238afe248a86fc37b21bd061e2cf8186a253189483751278aa2466a791c4b504c53a0616a8e80878b12bc1e24d63810a358a151c5c105450b262d6914c80ab015479142c385860b22799c08b2251026606e8f32807700ec04c5111852244f2491c5eb1245437e1ce911097e7157c89345c78b62171a114c5e904512f367108bcc830f16940c390de916715b44594bcb979611b423c8bf2a37b174439a863508093e161398f84a37724747ba4073896a01ca8dcc4b5039a042487d51b1819646c23e6c5f10bea0912039c8ed02ce38b40398075115a1f327dbc1c71f6d459622384c322c9041e0b281070cb545d62de89d6932314a44c850478c4a13d27f9c62502d53fc67f989c295732ae423a8ab29ddb173c8ba4e119fe22cda6e2c5bb0b7a2d0a083c167020e05926d1c52d1b4628ca6b4c52d123d017e70c8e171ad23844709805f1b89307e7768c1ea00316f42dc8b4e9fd73d547f68b12973b2e7423a9000962b060c58a84a70b4a42a258ac18309510d3e58a834e9d7f3fac75f4909824224225cbcb9705c22dba505c7bd14153a468238e90a2ef0a24091834b22ed46968d2824492ff173c4bf41878992061c69d4fcb81ee3f2a15dc2bb0e9d13062db86088303463c0c084c0a36f11b423c8bee87d30fa41aa51b58f56265a8d6c5bb0b722bc28c6c0a307e9) (ReplayFast.packedGroup 6 0x127426985d10e6e1b3c4c39107131a264433e8b91150d2646545822b1501263653f8a75201229ca4c3c49d09a6174439b86cf0e5e0a8c4c3898d0aa226424c6c6b5131a28345328b19159126365688b230bca2b324c3caaf157a2ab47c28a6292db08745ad47e58bce2a62365c2211799134e2db85bd13ee203224ec52d09390f1627f855d095e13c44c383c9078a159c899821b00560604584842f231913464b3898d0b7a15443eb449d893a134416c84d30c3e368c4b686cb0b7a3bb2365c55112da134c15185ad0ba21cbc36587e50dc51b2e365897186860b224b6c2a309a6132425985610ec215444208e851eea16ec59347dd8bce25b23b8c561096607c43b085990b2a25c2269cb912285134624e82d909a6187c6d184d309a20a8c2a88a9b06861b2c5618c2d1ee91b2e30f82d90ac20f2436585dd1fce164c2ca80a30a9a085c5de44d389a22e4454644d18546158425981f10ec216642ca897105462e4453e84c91586154483e449d8fba266c3ee849d14d211d4536449d8fba2e44151855915062a3455c85bd15363dd41a185e715de0b4c1798e210c3e12bc269849d0e3a17743b884d101ee166483680e2951b2bcc57d4a838b5a2ae42de85d11eea1cbc2f48da908ea2b123eec2a30fba441c7f98a8c929729fc5508ad912951f761518ff30fb929f64068ac90bd240924fbd10714fd26462d686e31ed62b0c0f28a82930f02a41a985dc89e30f2489b8e810b4213c24b8c21d0c9a461c34d8e0c929b16b47ef4947843a159c5ad46c9804e0622151c52d0546061c251c1e322250a8e4dd818703c6155c8748e150aae061c0f18b7a830f061c5c18be308c62f6a0c3cb83030e0a8c231846917f90a8e5c18187182211d45f741879706251c151894d12e2118c0c38fa90a52158c6014187928e25345c182a312e2154c231898722b2179c5fa8bf31706154c4a382a3129a25c423189870d9245642f48187170637142e887350c6a1cbc35189f709463a3c53e498797062cda4b8cb83183625c42948563182d25c65c185531082048c5f7494d85462e0c5f98dc50aa62aec580894d0ac62bf24a6cb8322b217442f385e90e6a2bdc5638635030e128c7478a6e85472e0c5f985530b56179439e894d12e2422414482e5054525c62d585e50dc61d3c7528b42929b16ac2f286e30e9e3a9455d494797062fcc4a68b8312c20a244c38dc50aa635bc4c98da512e2251c2b18990928f2e0c8ac85d10bce1cd44c58635030e128c74789469b4b16ac8b34d6f8b56179417282a30e792fce00f8b83173d0a8e74986ad054521f639b86cf20111b266b38c0710fa2c02228c34b08a1131e2d586c70d9235bc37144a3a28e2fcc692864d01360af400881bf031242dc8c384c70796128a64cc64d1e26026a5c2c34b15352e0e2968b8313a616f449885d10e5e1a8c4dd90cf14392e0e2968b850aae441c00f85cf0556359c54d834b13aa45642f385e918762e0c4f58a31147228bc4d1861d095a157c3444b858aae2a6c1a589bc970716f42e887350c6a450254dc5ab238a16042bf8fe291eb155c8bb48ef8bca18ba454cdeb08a6325a43ec123108321042bf858b10f911f6477891f220e11f20f0c50303c110862588420830300440c047e98a0223d23d3c5e720a51db62d68f2a8ec7170489a4721896a06a20c0c0d10301192e1888fbc8c2b17a46f845ff9f861fa2278c64b1bad0bd61ff90028587033c8bc408d811a0b0a15ec0f51e65007e3b182bd09e20bcc17a827b05ee007c5f242f589e21d8c30b8f290f4e185415e876d05e60bd42ff8de3081a43245ba45ff85b6369404f85fd0bfe06bc084900e85eb0bd4258855f1b4a3b8c7f38593177913c615e87631e521e9c30f90ab04f209ec0ba801f17ca2dd487784cf0e410af615e88790ec63ca42b184f105e62a6a278c7630ac621e479487a70c3e42ac1378db11d590af63b18f290f4e12c430f856309e20b7c179861709de21e46d888a91932174443e872f0e6a046435a86351fba3c9c0b49157057a27c2278d1b10c3e42ac7bb8eaf09e22dd254dcdb115362e0c4544a9b90f22e147ba48a9953617a44da47a78f4e1d8c454897d1cce417c7818f74987b15443864c2d8b7a2ae2454c7a70ec625f461682d90c3e157c78185cf1152158c29b4c2d96ee09bc7818eac91533dd44548c3d1859399e16c861f1b470bcc5bec21d112e368254dd01b138d266e8838a9a8f4f1e9c5be88791b46441c4cd91c11331368e43c8b7d136a47044d94c9985120a2c4e64b83a20e3dd42f389a696fb1d8c5bb85631b6221e41378eac8f4f1e9c75f4b7785e60b4c30f83228f4f21e43d389f10bd237147ba47a790f21d8c3d3856320021f5c52349f796ee118c5be476393ee14b475f89f70ec6173c64c8fa90a5a2e0a64cc55f0a42420c6d290dd0b2e164c2ca910104f23f242b28b890a9a13a41e7851f005201825c1cda3170625f42f289f11cce28ca5c1c76313ee005c2e7809b228e2fcc8268b8302e2005468f90db1ad127de8908b9d219a44846d1876313ee420c2a88a2b14720d2c2318b27193127de87e90cd2242368c2a889f70bd20a2c4a08d4b147143f63b191211b4643f48a1c9e312822b6451c50cda242296a0bac55f0136451c6d2808b014a361470691870b4605d40bd8d2497130c4425a90cd1711)) (q (ReplayFast.packedGroup 6 0x12c42ae83c9060e18b458a85970b421364050429385263b7243fc5b110fd08ce11981ee91a3146476442c5858a38f2454d04b1d99229660f8bce82a3366445281511a4122966cc8d1c80df01bc1bc487d88ca11ac51847bf9baa1efa411c2170495050622b81409023269413989fe901b03847d3480783b6356412147e58022468a1a0c341079d1f7607d84f486eb214c3ea85d706e90e1e4118191070e20e23ccc4b50c4216cc79d8fbf01611dfe206856e8ee717cc7b846bf8d7e3e1c124477184e626aa38ec119171906460c88de8826f12bc09b47158b66186c3dd42bb85761822387c9931602048c60346ff98420fd2365c2611c9519f62af83cd16e213da325c123146d0fc62ac83f088e7117c2398a108c1f16fc2ffc5c11481177637f84348b6f236c1a588dc878f0f1c468458d9dbe043a1b1c1e506c5149e2d6877286c7149c1b144c98b5a154426445898a462c0a283c5e51fd113262e284c886e33b2c1b883f689a713e42d6850718121c3c2c48e00899312fc613447d97d60d2c60544318be62482213c6f92266438482281c100190fc62f2829a878f07944694223974e2f52056c3c90e3a1774111801301590a6e0f285ad05350d7e21684b30aba0fbc1e091c306bd0f0e2ac8ed286a315741e4871d084e24542d090e10df207040b9433f843613da10cc0fb07f1006e10c801a860b3aac1f842698a9a159419f41f18e2a1d3c45441e1811e246a053c26d04562dd40f080a70f8645a421840a78032338c1e4855d014e02ac16e84b7020235540f981ab03ae070474a87990c99029e25b80a71b3507860f08d6908fa07865ba81e1085a25fc2368479145907865ba822b178618740f0835117950786115826d16ea04040f88bc30bea0d6430e84b703de078429681010972134c2e8872d1d260f0a0f0c4c9061e40e4854802b060a09a40f043c384da0f1c23183c317563c5a1e3c90d0e96291211dc4b7014e3642050c55d1d8e367c050800c81930f1c015401981560b742ae84b71f9e00643e181ab042e086c11d8109050613cc06483f88a1b3e3401742798a1a0b5c13c450d8aba12dc16b850d1fc20c1a286c17f0c1d13de2588b870bfd09b6296826c853718bc14d8c0e899305ec09481a8898f3cc4190433986de0ce224ec405036511d66c2917c886310fc00c842983aa0d821e1d0a115410d6609588a484db09b45ba43078792420213cc4b7079218b458a8ad484db09e4136822b0622189425b82db0aba3efc2c98307099e2f9406680a108623c640e68d6d00a20f1c7f98358860f0c44864877f0852378a136c22b04f20c1c25b80ab21f646e418887711bf207041368e9507862caa183c279045644a4216897f08f20c1c8838aa10aa22042183c55110222bb2136c1c704da0c1a13cc01f03c609e48898ff084f311d411582a3036b06d413c864a88eb007c0f18475093a131c2a88e9b0b6e2d8a263c557123a3a6a24ec5810b1a3d5a23ac01f03c6154440685d10e5e1c242868e9b0e6a18d427b8f67054608ac56e847515ae0d2c8a08ae688eb157c20282db096a44a48418ef50b2e07cc0ea8567203215347488b891ce910160148dc087e7406470641b5862237e4595876b22e606d2187c6cb1d050a8e0f7801e845714b4151822b061e0fcc20284750b7a174465481e30146131c2a880d90246441c3f2915888eb16f42e8910719521cbc39a81e30e1218d4051855108ea1f5c4a2447588ea158c1a191271291101620283f3061e08ac24e82a30aa213243ee80d90cfa154409191590bce2dca3eec5bd093a2d847ba44c98b7a174439780d9024613243ee867d14251f768b58b5c880b0c3c2de822b0546154420287dd1ee9101626491590bd225bc234896a87e70c3c2de849d0ba208ac15183f3098e15442de85d10e6a18d439785ad16f61b8c0f185e701462b3c2028a6a898f1cd431a855112e211d638e841b0aed0fce187822b054616f42a883f315863dd21f9c5bd0ba21cbc264916b158a11d4560430f861e441c11582a307e6131c2a8880703c621f40518a7b0bce40a489e40a385aa08748a380a901461fa4045903916362f9243ec2a3220e210409184f114ed131e15189430aa2158c278896312ba16e43eb43f38456158c6d885d10e5e0c3c2a8916b12a62102187c49d04560a8c557855107e62ab41878a630ac613c48d687d7156d0c3e13984c7061d0fce2f48f750ac646b2115c49d054608ac1f9887d220e23ec65481e3057a252a47dc3f30bca381a15ec2d5043a026c8a387e9011602a481c8bcd0a2a0af243ec5bd0ba21cc42d68b9115a215448de8a7109e2441457c43f384560a8c1f99107172229fc2a884f1169246ea268c28703c632621f9c80d157a17442f285510e5e4014559422b893a261c1f9887d01b21344115867d17222de2115c5bd0ba21cbc35190cf16ba08ac5d244d1893a16f42e8872d0d5a3a4c39786b5044a0a8c47d8bc112aa259c5068e8d0e563bdc2684967951e25d24aac979045625a243ec3f310fa1cbc8e3487da38e1a8c4aa8967131a21f48618b3c931b2c5c2a885e5200a2c324b3c49d11f60c044b34955893a2ca458389551cae048c58e43f3893a0a8c40685d10e5e1cc435a898d1322266c1f985ad0aa218ba4cdca0d151e2b224c8cad104562afa4c6c80d0ba21cbc8b58aac930f) (ReplayFast.packedGroup 6 0x2b64a2847f0f5a14cc2e6833d0aba0c7c27f818f056a17940b683c9078a44cc31e80ad041a147c1d08ff90bb622243a7862301261a3c4a68b2315121dc4117416d88fe1eb440f816d1c8d207e29985cd0bb6188c5d685ad0aa21d8c59047ad897e17043d685ad0aa2309a3d6c467142d19ce2d685510ce6117c5fb47698992179437a894d21a2308a23fc4e108fe0cf4264846914ba063c25f85c10ed21eb43a7871b16a216b42a8867314951eb623485e50dea25348688c248ed3157418f83c51b1a2572264c33d0a1e413c264874f0dea434422f8bf5031e181427084af079200f42d086f90832135219ec769097e17943d6833d118e235c38d874f129a2f9c4b7881e91af11ac598896f11fd231e15a84bf0b82231c5858f08918f17943a78757129a1b3c8048b948f5b063c23387ac8ed311a422f8bde867b132422f8bda81d30cf407880e91a350d8e2ac83628e27173483a460d85ba1d6a2dbc5b11abe08a42f6826f03c61af4857824489a712f43064459823a047c090892682a7054c1e3c8dd078e23a423188de878f274447285b711ba236c2ab88d30b6611644dc88e709f2149c26985e50bce17a42c588c711d6238446b876909620b5c30d875b078d116647289d111b6155c2d685210d2e23ac2f286e30e9e23746e387130e7a11644f388e291ab1d3c75244598bca234c47285cd11ce237c46a84f90b8e148c6f58459192d274647289d1014e23a24f3c52121b126e647188df20ee26e403f49d191c641cc03f88df1373118446e49a58bce3fa24c1c46100fd238e47188dd08be237a3f7c447098610f46f5874f0e121bd43f7912692970b744d248f9854e252a411c55f1045201e103880684f3042c69340a1814209e20c0c02503010b160df82c4863b0c7474348d98c4a3a5a422cc01064919ce2f391648a03155433943398a020ce23f0c4ff152912161bd84848d371884193c5e304c613bc19383b3088a3b3c008871680ff285403f9171143501fe03f898311b101fe3d68a191e4640844e884b90d36211416d82dd13f201fc3f048459e46408420584b511f2426a34dc9d10d36279c50c81691c5a1c9476786bd054e1d5c42289f88d371eb450c82d722e2285425a909b1e464084205869a898b0a9c262498394221194507492f9d263a923d6c9d113720a2449787ad141e352c2a88a168d3723e40bf81771f5510be34d842e8f6305b43d88d5092db0bfc16a896c8f8b15444c144c58c460c820e8c5e70bda1af487890a71aa213140e88f608e0f16c42aa874285d315642d89050843340642fe909280ff1f144fc407980f201fc85c8218825b449c384871f0e0e3a4c2a88ef7025a37ac44282e90af10e0e62e8d0f0706342204bc0e7012e45fa541c34b09f2148c893870903e12a06259916294ff09847e64a7d83b63c8412240c58c42172c0628b5909dd254e4a9829c94f7048c44b4a778c3240ec2d347a385e21e8a53ac9b3133207944ee4a71a0ba296a1e3c3c711c90b2e30185990595043e7b9810e94db16bc2d88ab291f306ac8a780f711f11d2e3a585511c211d2e2a88bc71d7e10b45368b9f1786040430e84b917b20b9481a874a94db1544535cbc71fe63afa2c4cafd0b11298e32d8162934b0294124499f89663b1219fc4b1067d18c670187110d560a5c2c5870c87470e8c78e447184e626da039c07314da18c4532855116f501ce53284711ae635ac039827314da154431889a51346265c2a88a630692267c21688411ace048c82e90711179298e2a88a9a934b26845c289a288e335ac039827320d22992039c07314da299431889bf220e2692039ca6d0aa229943188a6308e201cc08c8841211a2992531c63104fe14f4535447188e20f1a039ca6514da09fc0f78a630556029c115807308d235ca536c2ab0ee209fc7054a6b85563982318ca651b1a4404155891104fe14b4502877119d614b44ee85550bda18c435585631fdd299613f918b03de43fc531c2ab1c69284e2c58768941b38c471949f78086057409948f987da44fc6d944d591f213521b2c4e31479055e1c5836502ad12767eb849c93373e340334993875623424c8c5ad1bdd263664286028a9f16cc30d8794867f05fc10e854e848f157c16e824d048e029419f498783de09fc71d411d926626f408e88dc92ff0e6c13a454f9d46153a380c2df0c3212e438049798f86046477386a10d461acc363903f09f9225e2d78aa28d370b64326821d1d02225c3f4859f059e1a6c2098de31d660232217c2d90abe087474088971ffa104c58f8eb3234908ee2b0842f047645324bac169179125c62f290168c63277417290350c6125be153916092d7293c51f845f146525a618f8b088ca3146c10345b98a7a465a2c4c58915fd14962dc90430a490ab62e7826d05590496328812492cf122426a495d9556309a4aac1ef21fe333a330c6610cc5252e3b990469293071c71f4945a1a620a2490c4052255247683f8e268ee31dc4502491b8b82275a47dc2d5043a3ffa08ac5a71d9a04546de46478c8e1b6488480b8914b06bc0d5810921c5051e0a4814701963b623f6c5f50be209fc7bf8fb1049512ee25d826d114a307c60d46318bca1fb203bc85300ee18c2457c551155118b616a861f05e611d45be403d895e157401e88ae89b334942d19136860f1d5c41440a185ae))))) (q (q (q (ReplayFast.packedGroup 6 0xa1423b83b30bb61a5c26f859b093e24520d0c4b50c4213bc16b84c703422ee46d980110e2e11de0b0815108ee234a263c0850106021c251cd5b0a92358a0b5c62102d611763d484a308b9131604180870a01128e16b90210972128c2628851109a118442a44c5898a218c42e846110c11316041808708dd128e0428089010e1ff440088050ff61fe424985c90d76427c37d88130c521dac404447f8ff2170c84f447b8a02155474c44778106021c3b3875f0eca11be249846b8d721196097850088bb08c484d44599d4218a221ec6290de6198a218d18707e7157c10e83f28847365c80a869087e31adc24943c7810a02243148e8b11050f1602487ea87871b9c7ea43638ffe153c3fd435384621e7a111c26d04462e6219ec5cf00e50c9e746872b2195088e296822b04da0c9c111855715362dec1a581e306c6179c1a983c31082046419e87b515310cf62bf833f067a2fea1e1ca69067e2b921a9c55715360d2c1a94363a2b23bb21a9c5e913d5088e053822286a308ac251833d843a157c16b809b228e2c4413780f50c662f9416f9084864f2da47f8420f841e270a192c08f0122034c06a86de863f0bfc57a8e0e85df03f421a85610bb90b9e737824485b32f3436482ce85a73e6412642a780520a920c0c5ed1eea1aac0c08fed15f90a962af850304360a6a064c09101910a6e4c0854c84bf2d148058c1c8277074c8c2412186962272087c1db1ab20912075c1f90261012607582a7078e048443e80eb054e0f1c0248459026242fc090846f08ca01fc09d89d5137a41dc3ac85c9051228d43508ef91d261ab4152876f05be043c51c9077146a37ac25c8d9d1a722872087c9d5078e04ec3b58ee9145e111c37785c9097243ac22e8c6f0a26171a024c0eb054e0f1c09085b305b611bc232807f10fa1f2425a8df9225232c421990770972106c51a810f009206ac0e088d9146610f43428a38809301243cc410f81d60a9c16d84b5021e0734101815083f3080c452412181d60a9c1e38a2d04be0484516907303f104860908a3e84bf11dc51e412181d6287c51689bf054e0f1c4eb8623024229042e685db0a660472090c34b0242148c27c8363176a11dc5228e890ed628f20fcc0eb054e0f1c08ec47b00fd041e38c8f1d10a503ae0758ebb139603ac0fc88d3137e2714083811d1bd61d4c31a80eb0c463af42908551087a15e420d826f11f208f64e1845f1379047607584b9097e04744e141f981d626fc07584651379070e6aa8f7c823f106c401807e81d73aec08f89e3023e277408f85b1020e03ac2a881c305b229d47fa41c38c463af429085df0b6a179483c86e30479047e08f84e101d63aec4b5855120821794522845f1471047e08380eb0c463af429085df1d76047c52a81c3149d047e5968289023e17940e1893b1466352c76b868312f9070e2f285512081047e5228a3914b6110427c8bb522be28ac34189b0820f188c08380eb1eb23af475d811f044a07bc0fc8b55186629c41448559038507e629083f114ad047e08f81070b623d6475d8a5114be29044ef8a5703f215443b141f98c46177c7ac8ebb135a166c2cf89f3230e07e432641c3998a3c120b3c42300fd047e7ac86230bbe047c2a985550aa2070c5f38f590c46177c3418aa502ce119447941c397ba1a0c54f411f9eb23aec08f8a5e82cf12cc34d411f8bca041c0758f59023e410459c411f820e03ac3118ebd0a42177c7ac8167165a24f408f829b144e1a0c4d64167820e03ac7ac9041169d047e2d88f9c820f041c7ac8ae8820f3d6457883530c46041c08e83271d763d6441686230bbe166c2cf84ad08621dcc68c825f1f6e43b4140411d8c463d6475e84ef0202180455383b30a71041e23288d281d703ac51680eb1d7628e4311811f0642047c0758119020e063c08e81c305de188c2ef859f02c6059c1928e2d01f22d9c44882d083873aec3118e0902c5047e18f80eb0232041c0c789bd0512047430082d313d60b9c0b1869b02723bec5184107820e03ac499410781d604645968107146211ac46e40eb867a070c596862302323af4493811f078e059c0b1869b1c5a12cc3b9817101d6113c6a341c3867a04640918121165a188c2ef859b1d760f1c3bb81630d36180425684310ee634640e1825f098e372c8c38280867b0cf44df812102460cf449a811906a10d8e2f283c30f961f3c096433d867a0d4e22f89c2867b04640918121067a0d4608383c6867b117c49c431f93660d4c4ea812312b60c7c22f895e863f0c7c1a989b313aa048c311895b06a2177c19e85b515062564839868312ae0d8c4a1435382322cb40838353166a28c4235890086a72cb408c810713660484481845f12090d464d981191eb22ce4091812112c6041c483431f9d762af47ec8ebb02322af408389091679041e16d86230bbe167c75d84c5020e0c940b1831f04be03e471681c3002245ec1408bbf1e162eca19ecabb0246258218fc62314c60c82117c67b0645083e77389ee830314b45a6416d841e224a09bc93b1256185449e40ad8bda3534355911a807b00f420f84bf1ff21d5438184e4807b132419e818f097e11fc3d680ad02da00f43b4874f0e3619cc5a7403d8aba181427084af07920d4401e83530b421f8437c8181170204dc22f8ba082db02b426485e51052117c3a7894d1805) (q (ReplayFast.packedGroup 6 0x21c23f87fa8103021c347850080df006c028808080bb014400d8081010e152402e805100de212c17f883305ca3952037c01b00a2017404380a5010a045c2e0909f00dd045e431805100360174052811585c6045a052c085010e1ff43fd847f10250176028801b022a029402e880b097e201202ec01b00a20454052805d13de12fc42a405d80a2006c02e801b00a2045405284bd010a021c15f86b90dca045c43283c91a5e217a08bc085010e0afc35c812f01061402052c0850106021c4358813014a216a08ac051003607443f884bf00b9042641a82e31065029623582be8103020c043886b1026216c237883080bb0214041808710ce22ec4f7880b08d63542028c05d00a2152404380851bb901be40c85550cb1017602883191dd235840df82fc80a302140448de70036014430d85b3033a067c0d040518b9616cc0448083010e35f46b180511dd21ba42a085471b0101462e580830112021c6be8d630b663bcc87981dd229236542b1806f118a364c6ab845b0f9d006e2d980890106021c05281150036014402e8d7d1ac60204774900f058a045c7b14081814a020c044805d0036358c1818d8f022a06346ab80511b2a11540e8405d8826014400d8115014a16cc2a481bd00ba172c38a8ee9058a0d0202ec1bd0106021c1818d77010210fc7bf805c8103021c04181bd031a354c6bf84e91af6116c0e8405d9d2a009c08487c3079d014605280850106021c02881c10945014608a9058803705f400d8177177d006e0be8bbf02fa153c00d82c720f610fa00dc01b02fa014410f8261087d01460bd80a502fa16cc3ca805d105e45340288bd280bb02040bd823b00ba12dc1f082ef22f901762ae808100ba13ca0bec0a5022a05f48a38545124105f605280830112021c10e8d7c822b029416e84b11fca0b742d9811502f3186c1a941158962029416e81ab0366411406784b10abe05f4052808102f2426408a854905ba092c7be81ae822b42641e6855f09620b742d981af025613dc169821b1d660454125417985ba02940bc855f0d7e12c404080890106021c2508d7d1b1e365410d918f03a2091c11a858c848f022404184551aad074643188a305c621520d9c081014a12c40e882dd036608d609581ae83a3157c0be817905ba1f840e8802b05a6086c1308969220507460be87e102f200a4584867c836705f425880a505ba06bc7be855f049a208c14141158b9a06ca052c2dd0b66029430d8353022a02ac0e88085010e091c11a887310ae460c4124235810a02242f382350c51091e042808710da21448c1881c846b16b437d8235205a206a11ac6fd0d7a1bec2d68493205a213a0e8c115010a022442c88ab1056124c35d86fb0c52223a060c3c31a5d02fe10e82cf05f62f9205ec493106102de4258493103102960558225016e02f405f80c1010a022404380a5046a0454123886710ee229c4f785531aa2074435d857d0cbd091e04280890106021c16086e10d1611dc42f4235917609a44404115822a0214043821d1bb9029608a80ab0962029418f80ab010a021c19f8285084211746f98dfd046e08d413290b3048d11760428087083e22044278d510d7a1d5c4148870884302ac210841f11020b8c4274421810a02240438dff0a9237ca18fc3e31e7a4292142c085010e217c42585530cb22062052c115014a02ac43b8553067e22ec2f28867010a021c4f78d510d7a1d5c142842109721c6c4214285810a021c10d8c950bd9045614285f10c36045418f817902fa027c05287e10a9a086c00684f6863f0454142861b0156089404280890106021c18f845d05821b84345885f110211de42788731dfe3542160c085010e1acc16088651162354442b42c18d663bf40428089010e1b5c24a82c110b5117605b80bd017e0304042808910ce21dc45d88a713de154c65681d0863f0454142861b014a05ec152c7e1226d09a60428089010622c4451868b0c923d1a08ac2a5050a186c45f83e30be2066404f80a50b66117408a817f02f2128427b83cd1d9a25a42e985d50fc60de47168a0d02c614ac79a831e822b1174142861b054a078c0cc809f014a02ac04480831bc2123408a88811182066e34585ad07850456042811510d22164455889f05c6418208ac18d09d208dc1f185f10b66066c3f185cd09fe09a408a84770a660ed223bd0b11215066e0f185bf010a021c0cd8477097e217c84f884e891b02ac04f808102ee2c243f1848d10d2217c23b886a891b42fc6f0848d115e2302246d0bf115e0214423888f20ce22aa23bc089010613e4246834b11061fbc443445d850a186c15288bf013e029405582250b6602dc05e80bf01820204042886710ee22ec3e288b50b5a117445381d113de05dc58487e30fde226a22ec867010a021c0bf84a109ee27bc76685b5161d0a96142861b0be202ac0408085010e10ac152886711761f1445a89ef0bca16b46e8442b813e0294055833f02ee05ec10e809b16120a9c36542a5850a0a9401383cd1d2a15247bf87cc854b0a1430d88bf07c617c405280ab08561f3415284f7101a0f3a152c09f01560a940bc83cb12d23aca215c61b042e3b845058e1e850b067c2d9860c834308c4301416b9e7605aa0cdc89f10aa21c4441834b0c2905ae1e2823102d6117483b84b50c42426c16b8f23085613bc0d0819b0382) (ReplayFast.packedGroup 6 0x4260248a008183155482840bd870a01fa05bc37f00fd029616990e48147099404791aa81431dac5ba40898c962722043c40b2039021616d82f102ee1e8c0d481ab059a3cbc89640838316062400882d881030bcc16d861f0c5a08746d0809f059e07045f2406f803604b2028cd4b09a2193a01ec4ff2265006e028872f00361ebc2de85d10a521f8c2b187f1007a1ebc02888d480bb028c15e405180a2223c028805d010221b2028c05d00de1bd400d8085011218a40418051014e22aa028c4f10d6a006c05380508107022404286f50c521ad4333803d0612020c439881b0926198c427833f0f0d0206053801a80df1f1c03787ff0fea022404286f50c52202435a86670106124c33187fb01421de2037c083010200f202ec68f007a020c043805d00de1404407406f8112021437a888f0c520f4435a80a503c601ba052c03d0612006c0c388ab067e0142037c6a310563fb4423405d8da201743e3403d803600f413687de80bb022404185571ae10146415849310b100f640c883500a21ff401e886880a321a400d88350b7a0214044822b0a5a174439786b50dea02dc19f8865092a111c431403d8106021c211401b80360f143dc401b80361e940418087007a1194335403d8c56030200dc03d00360214044808300a220943be881d0886064a028c05d00a200f4037888714620f1c379862a80df0214041866300de19a441f8ef9219d01be0428089010610f202ec05100361e5c05e878a80a3021404480510cd2199477c8efd00ba00f400d8793104a221c0918759107d014601e801b010a020c03780510f262094331888680df006c1e2808501061e14084881880a3006c3ba80850112014402ec629092a111c44140518f8e1bf435e8efd0bce014411887eb0b66021404180870b5e198c40a8e8d102e0b54349916d1035014601e801b010a02240418051116201743d0405180a20294037803d1462229c0428089010618a437e866f0cc6270a052c06f007a0f1404280890106029443281170c521bf433786631031045e1e28860814b01bc01e8de102d604bc441816b025e021404480870b5e18a422186fd1dfa1ec433780a522da045a0b5c7eb0abe188401e80850106221c0b584b310e6154c0ca882482d700f43f585b30d12215c412812307e104be0428e46822f157c3f580850106267c08b86631035045e2af87eb133e21b2052c2d510a901be03786fb014901be01e801b00de1e4a052c01b0f020f143c287551d4901be0428089092e1e3a028c03d00360f1402887850f421e4c052878080a300f4042808901060144458805d8326111c4514051807a021404480510c56199477e86d7104a221c0918e29107d014601e83c5010a0224041881910ca1b5c37e866f021100f601e805d106201743b58051138501761e280850106030402e806f10c2198c0918d7880df030411887eb022e186c02e806f0b660214044862b0cd219b477c86cd219e0c3416f8ee910a21a2424d84991bcd045e02e80c1007a18ac3348ef9219e225202ec03d022e017445d889508be228a02ec06f007a216c16a805d0fd5045e3b58843106e117c41d40c180361dd2037c03d003601bc3d0876b0f2e1e2c00d80bd88be1e3a037c06f010a020c05e876b1386045c51840bd807a02140418895017a1aec3368663106102f601e80bc80df18ac33286b30926014640e845f104100f600d83c5018201bc3c2805109e2212c01e886280a301bc1e280c10bca217c69785530dca014208bc661092501be0428087018201bc31586650d663544749866b0dca19bc2f2808901061a2c08a887b09e23a9441941158b5a2232037c0c10bca006c044808300de13c43c3819b0f3501be00d80c10f0601bc3c786bd060d03062af87eb0b66006c1e28085010603043c288670c4212b4344884b1032124c35d866d0213198c43040c18abe17943f580c105aa13c40848877116a155c2d6808901061ca437283dd069628c2084c4ad1d89030600d83c501821e0c42a88170b8204541728108822b021404188510cc61d7433240c18182006c3ba8085010e354435e87570d7619b404186631d4a20da060c085010e20842e08b0e80df006c1e28085010e1e0c6a8878480bb12b41188ec480a30d7440c401b8fd60f140b5806f0fa6014402e854f003603042f3808501121fd440d881d0ab61162060c05100ba006c3e385b10a9e179c15a8085011218a437d87430182154c1b140c18ab61f0202ec7d900361ee403787d31bc2020c043805d014a204c41885b108f50176042808910921fe402e8814814b0b9404280890dae3db485d406f80a20b5c2d9817900a2006c05087b900de28c445d880b108616bc549827312e101be03788130fea1ffc2f285b1018101be0448083010e01bc2aa85010d2a1b9c3458881103616c46ed406f8106021c232405d8e0e1bec36b405180ba014400d80890106021c17f806f014a1fec42d883305ca394c6c782731cc6096c7c840a58036014403780850106021c052881310920b84235828c814b006c028806f010a021c6a886bd0eae029442188291075029604280871aa21af43ab86b9025e13144059027100901be042884b10d6219c41a87250d7a1d5c305886280bb021402e84b900de029442588350e4a3e0c38d40a58036017425c806f014a04543d940a5810a))) (q (ReplayFast.packedGroup 6 0x251c4f840659b5e2782014d195004304f401485b30a7a00a4010806500f63172010c065005216542c98021027e40cc62e80151d6d008603280210052164c2d98ec90a76343c62e868d011e3abc2068bed1efe3e7c0fa8eb280cb07140148065223201fc1b381b080cb00a40e28ecb0bf217dc032814106e1019609f802900ca01fc1aa885283db14f468a41c580524464014807f038a0e2c68741c580520e7c03f41b1873e0e546844195806a00cc663415f8706057c1cb8c5482bf0e041c68c52828323f41f7413f8052446209ec029017716cc68f408f80fe17e42fb8d1518ba0df468483550fca07b402386fe805300a4010c00f011e0084045879d1eed00a6014825d017606c40ca8028817706c401485f90bf602ec09e80f90766411c45985fb0bde0c840af85950b2616642cb826519fe181c8d7821e827b04f405d85fb036217bc55340bb8052143c13081b1027a05341bd85f90bde0c5412384e10cba411c7f984ef050208cc74b91a707660e9c04381c502c20a9c1b08c9d0176312c62a8c511886311412c8140817704fc05d8c9f1956329c6438c930283072c0a0413f827e18fc37884871956115c64341b99d7e30620d8c26104b60a0a014c029027b32942d982ae80c30abc6614029837208ec014403d8a3e4402014c261050204f42ca85f704c23ee414281b90b2616642fd85b30b2e44042b285630a3e431487686751e3e076c030854d002600a475381b1007a08c42658b5e836316cc70e8a3717f20f3c0d88fcf04d2048c1464231a1461be489241b18bf2087c73a9046827b3ee414281b9029a0dec2fc813d083208d468b8231208e15a410f413d84360894687859504c2164c2cc90c5027a43b4759850f0a3e076c0308ce5039206c414d8d0304ae0adc1098c9b0d0e070471686d91a2e0dac648429b862a34020d8c5b313e904f60d883090b2617bc30290bd0ac6186468182090382071409e4285850a2dd47dc82338bf216542fd85ef0bee3fcc42284ef0546007c18e84cb080a08cc14d4285837208ee07c80fd077906e613081b91efe2034071865d16ea09840dc8f7f101a038c32e8da70e7605341bd80f504760ad420781e31aaa08cc2b18cb9053a1794142429d8b6638745328f7f0b2a17dc130826f0bf217ec2f785a90b2e282415e89f505960b7c754830b17d21b1c21386a311f61c7414e42bd8b663d5471586ab022a30d215ac5b314ca17ec2fb8549049508ee2fc85b30bee08ec1fa8be8837316542fb8261029a17e42cc85fb0bde16cc123865d208e3fcc8d48f2d0e760ea427791a717fe0ce487684b9010e071414d81611d8208cc0ed81190356061c5fc828d18ba340c6488c6d03723372146c5b31c3a27d41349063149509962fc85fb0bde165c19081c7037e099467f42858b663074605845f185d09a62d9893e84cb129410f413d9922326c66e813d04b20bb212dc65d048f16cc5b5423b8bf217dc1fa85b314ca089411d8e1d146e091c12d8c591a2231a41eb8a7b0e89096e2d9841f14a5091e2d98a288477317468a8d131f2631b211ac0df1d5d08c62ca85930b32165c1e591ae843f16cc25d421b8b66255210bc5b32201081e87f8c728367345462e807f223a3c741c88d088343085c1308f8e833f12d40d0416d8b7e23bc83c894d1fd2309c385871f0376145c2bc8259033d045e2d88ff6817f0a3c87c409f85ae022c04f80bf02ee2f9200ec01d16e9042627c81b2803b028408b801d05ba3de40b6861d096a18342b185cf021214d44a8416d8ac6173c41e8109896a081a00ec76b0c0a0074084847902d900762f3821b003a16ec2de903d16d229e210dc16d0ad6045c23188a121de2f1a0b6c0a113fa087c2dd821b153a46f42e7856302d9086e3b580a70a5a16ac2e8821b0e5d087e54b8ae316d22fba10dc7090c0a2a4437185e70b0e2fd4084834717ad045e2e78563043e440411590010ed6173c2d585d10e62045c57b91a104362b6a08bc22b0ed640041448ca9022e078c2f381870e963dd210fc22b1c21086e6c685890e96029c2e88af70e624412103c56b2351077625a860c836b288c03f41819e1a3c046a740a184da3afc05081b501420a8c0c0861f05ee3e7c85541818c3e0b6c103831120d644a2050c0a104da29aa050c18703c6028410d856304da18141bd81090bce173c2d590012202060482b8ca903b9086e1368bc6840f098481741f5a18a09ec2678de283bb154c59741d1937a06f622f89be836717142c841a185ae3b1202ac2d7061d006e00d805481df006c077419f80361a620cec01b03e9066e00d8c668017006c005415f8832185c89c414f829e057c474410f840e043a0cac0490a6d05f6302817c8327133c080418d821228ec2308a2e82fb04241bd8ad3149905e6024891282d717ac509411797ea262c09190c68213293408b8109025e27040b58179167e00720bcc5e913da08ac2a88b3f0a5a174416483431246078c39a86350e5e1c242bd856306a22ebc5c9915b173505ae5fa8463181904be1368a46825b0bcc897808185e602042b1842e821329340848a4a822f29344e081091496291c2a8901f21d104264e0807f02120c2430d86970e2614845178a4713b229242a8828922be1dec4d381e3025a17a408b89ed0ad63f348a3412d8a4e352c5108715126d045e2f4809b13d9) (q (ReplayFast.packedGroup 6 0x337429e803f0a320dec1268cd7034618e436a8fa1017233647538cd4807300242d9806b0066143c001910f0cf23cdc322863921ae0dec618807b0a7a345401c8bb711fa3422035c50f000a000c6248cbb199a0bd42ba8cc90a32333a01fc0090a1e16cc29e837b007e1484002800300423b5c0358c4d197e334c7b281fd233a43fa035c5210a1e01ac6248cbb05ea1464664406b81e216cc87f801d14e20c0443a8253080206ec0ce8c4b006603ba01fc0050006008462c8cdb00d633ca014c0090a1e001400180210b6600a4618803f0aea316466d806b999a3d945d1910e807f16cc0108cbf21fe00be296803e8053001400480210a1e000c62e8cf51a2a3374667821b1eca443c00e8f5b14e20c0443a8401033500260028003004216cc29b910118ba33d468a8cdd1eca09440d9837b001215246898029199e068c32089510d3e0c2413b822504360a8c7f98b74805307bc7ca822518da00bc7c68732801316cc88085371a2a008467a85731eca339400481cf0052078c0358a5d14b2222c38886ab0b6627240108cf512a20c247aa821080d716cc29b910119ca002439586dd1ece32a44e24029801200842fd85b30bee333c12281eb21fe09b40394005804217ec2d985f703ee001429b9101041600240148ccf048a43fc4d68525135500a601085fb0bee074c09c4009844a07bc0108cf5199e089c6724005800a00a4002851d00f60024001806a80f7000c2d9837b0a7a4472035c5b300e607bc287851b1a2a343c10d8ccf07fe007c01983d105d611a413a4009800a0024014c51b18b9002600280090a36343a004c009000a143c00180210bf617dc28d8d15223a01fc1dc8029049a333c753803321ae344c7da8fa080130084002851b19e900160108005189a000c679839d00fe148428e83bc800b14842878003000a15d428e8d0b071a01fc1dc80090053014c7e2400980423d942fd85b30bee3334019833b1a223a9c634824d045a244487f4005800615d462c400380060024014800500d600fa002c0090052000c0108005197e33b4030c505007f16cc6d64005801201ec0148003000a0dec2d980ed00da18e479b80612202143c5b5842d007e296451b8a290696331c8878cd4807f16cc00f82ab007d018603d80291f120182014c0211946000c004807b074200a46238c9d006602ec65540878816021c3908438817716cc0a08d42806b148c0dc4029988e01ec1bd8003004200a41e883e107d6332c678803518c900a60148ea7195d00a6623800300f60dec0148003030e17dc01085fb049a16cc05d90ff18bd02ee00181870b660252014c0290042063c05d8ccb19e231940d18f8d1fa102ee2fc85fb06661e440d7407b81760022035cc490a0a314a030c217001100fe0108e051986443c6744039999e008467a85fb0b6617dc1268c6d00e643fc15183d100710026004850f000600fc03d837b01ce31246678cc9075a001403086390daa3cdc1968ccb0a3632ec0318549197901860108cbf01da16cc035814d00c1039e623803f195601ec07383ad1971039e0198009007e01ec1bd850f00420eec0738ced01da01b431c8f37221e146c66a40e781ce008465140e7865200cc1bd850f01da01b431c86d51e6e039c28d8c9e81cf072c212407b807e000c03f807b0006311c03f80210bf616cc2fb839507163414677835507d60f441268c63045a19dc0a6848480f731241c58cc8807f32e42d983a70a7900ee5f0877e806b143401c4029804203b40738c60801332e42d98536800b0654629803f1891000e0148005027a000c08c8161027d000e00185b3220200846518c47027e01ec1bd8003020a1474004850f029a3ebc31c8f37006a10a4650403580c6327a004c50f029a00842fc85fb0b6617dc6208c3718f231f463a827d006a094431c863b1e6e1914369806303f631dc0e4800902863c340c08549035e32041fb821507ae00ec195834d045643dc56f4143804231e411282371a9e08542a48c80820b148408241418a1e440209fc005188e070c09f815518e104fe2d988e9011f0ab448f400380f6000c1d38cb8800701ec0478003077504e647b81ee820b16542c98fc70a3d000e00285b300060abc002810502720582082cd5503de3f5c01085f90bf617bc2d985f706c2349c16981d5087e103407b843909de19ec8854003800a000c0828c86800716cc00285370a1e07bc11280210bf617bc2fb813f18f20aac1578309029a0c8c0018a7d18e904fe2d980051aaa00842fd85ef027e0acc0a08143064505062d98c8b089e055448c826d122d04fe0028161027b355401085fb0bde16cc155865b0645023e03d837b000a16cc62a8c5318ba0ca46aa85370a1e023c621810518822c9c229871718b504160ac81c2811f35540f780210bf617dc22b8b2706d2310436d81c306c2349c76d814d05a604140cc8c4480f701fc88c815f0812101476e4005800a33e4014c053004217ec2fb81ef080a07cc1ad83eb05a500160f180210b6607bc6748c4f006a00a4680853d0a6e0e9c1bd850f19f6194470290d7000a18e42018f3719fa018c2a48ce080cb09440ff90d6805300a40108ce90ae216cc70e91011a3e30ec032842d00f6296451b834b145101ee2d991010b3217ec00e8fa90ace251c3de896d19ed01962cc85fb0b6608a4032801d0446) (ReplayFast.packedGroup 6 0x4173413580020d02099c0010c1904c60008a76825f00041ba4127800222a2092c00105250416000849c81df00043ad40eb800232c2074c0010f29039e000916281b3000418940c380023d2a05dc0010f7502e60008f0e812f0004093408f80021d82043c00103bd01f6000823e80f7000430140798002169a036c01d1ede44342e8406b895e00b2005c899001501a6000908280cf0124154402d805a012450089c113b200b4523817d149a01962a8811680c714ac03f4061890201fa026c2e30b6d00b65238001005a0134030900d05ba157c52582230a5a2cfc5e285d1149a1cb47498a011d4a2762030ca4b148e14b45258a47167e1544756404d825e292a01ec41d00fd00b64ec802d031a270408b8551148d00e61a4807e805b00b45004035925e1b12019c5ad0c6d00be0008a80805b0124525822b148d00a635590948043140c0128221051e02fc8998f7a802f005c00e8fa90042007406c822b002e1c3a010c22b1389005e1ef82e50b7a1d7436240059c5e0a62001c52900061cac358400389fa1af43ab84c0800300a400185f70bf600bc0f7804503e6075479f815d00420b4c7ae8001005a00141d58c8d076617bc2fc84ef002e16cc6598c8f182500160028001000600a42fb85fb005e07bc02281f303aa3cfc0ae802105a63d742fc85ef131a32446868d16800b000c017802d0b2600042f785f909de3f1c00b85950b66148400283a90a3e00d452e4001800600a42fb85fb005e07bc02281f303aa3cfc0ae8001005900be019802d002e000c2d9802f00720eac1d291151a1100e60198119002e00a42d98039119a120c00185b304060734159403980662c9c00b81ad023200b40148003004217e42fd85ef0b6617dc0ad8075191243fc6ec824d048a13d421684ef04ce021c0b8402f807a00cc01680170052000c01783af007200fe0ad814680732c9c08c8c890072341422b8c8a805f00f4290802d076a000c2fc85ef005d00f6019802d002e000c1d483a5007a008401c8cbf0aea333201ec02119da15d468340398b66113c2828c04806700b400180330766001600282468067000c2fc85fb006603ac2fb80210bf600e412680170b66081a01cc0330406000a019c0170052000c2fc85fb0bde16cc2fb815d18e6263452c850518fa00be8738246805b000c01085fb0bee00bc8db802c805f445c001402d993a005c2d990fe802f007401684b9002e00bc43a80330072232a019c02d002e04640198001800601d4014815b004217ec2f785b311da00041174033802e01fc2368b26802f00a400185f90bf617bc2d985f7002e01fc019815d0a6214f44c64033800617e42fd85f700fa46fc03c8186802f005c0478028802f00a401e8033005a000c01085fb0bde16cc0ad8075007e005c33d832311d900fe014803d006600b425c801d000617e42fd85ef0bee263443a83b309ea2e7201ec02d0052000c01085fb0bde16cc09283230072056c0ae88ec8073000c2fc85fb03f100b601682468067000c0ae8130805b17e42f784ee8053091c00280030b2a164c2d9802907660ea4680803d000600a41d98d01075e33e47e38061198500a62d985b880270e3c03f4009882e0902002c5f90bde13d2001c005000600842d980090a1e00a40098c4d19be334c7b280631e6e18e4016837b186214f467a402d8042068c0368071197e00b4018814d1aaa04cc63c40138b6600a4004850f000a000c01085fb0bee00e40f78d55044a23dc00981c9007e3d940198cdb04a232dc7ad8f370d3a18e413b8309009a0dec61881ec806700847b285f70bf607bc47b81c9002608946aa850f0bf217bc2ba806500660c24033806d00e200c40a6813318ea263417a851918fd019e31c86411e6e1a7c65b8277049e3342019c06500fe16cc2ba85f7004217ec0f788f70392004c12484051aaa143c02686391e6e32dc70282b1006501962d9837b0a7a437a026c06d00e200c40a6813318f500fe01485f7004217ec01c81ef11ee072412485b30012143c002800318b2312c2ba8cb718ba1a0429e85190d860dec03d403386f63374287803319aa01a431c86d50172146466b40339f763a9c8038cd719b202ac7d081350d8631d43218f44805317dc0148f950bf2000c0ea81f300a60fe4027802d03de08940048005004216cc4be803301d200fc62c8c3f18a615d40338c5d0c8e146462a403f8bee17e41fc850f0b6616a401f8cdb18d2341c6418251068a0dec0368065012e19040c780890d3e007411582771fee1c3a01fc50f0aea00fc6848cd505ea1464682403f8a1e2edc31c863b0daa191405c806718da14646314033804233cc6268c6119da266c5db40298012143c0028003004216542c985fb0b6617dc01c8cf3189a32fc6698033039600fc28f802919ea08941268d1f186234a40f5836f0c7214b42828f37146e290c67681fb009a030c1ad83d108be25fa01fc021007232fc0028cd3189a00cc0018f65187233cc2d980090a1e148429e803f06f608940d181fd03d618e431d85510daa19c40f4919f0512146451b8cef05d602e439c85c908820cbc3b640398b660014004850f000600842fd85f700d600e462c8c4b0aea443c62e86810a7a00fc28c86c306f6093403dcc55065a02e462b4039801216cc002806b0a1e000c01085fb0bee3d9401c8cdb0aea)))) (q (q (ReplayFast.packedGroup 6 0x67e8988474833b44bc5f2419b8a5e01fa07ac04d01e906564ea845f13b5064e17289d683230ed41b6807e820f041c03f40178ca6005a0c0c181181d000e001898e831b000c284414f8006053a044c0030111062e00188e88313000c12f4187800629720c0c00321fd0256001809482fb000c23e417b8006408a0bcc00317d105c60018aaa82df000c5c7415f8006462a0adc00322dd05660018bf082ab000c5bf4147800624fa0a0c003167504fe0018a52826b000c530413180061f9a097c0031695049e0018bea824b000c60e4113800630ba086c00316ad042e0018c0a820b000c5b6410180062a1207fc003160903f6001897681eb000c4b940e3800627d206dc003132903160018a288187000c52140a7800626ba052c0031391028600189e0812f000c4c4407780062592036c003146d011e5c3802c80531a347a180a4803f3fb47aa8952803b3fb47aa8a72802f01dc03f4003800600748324003802e000c00e8a4f001e423400f81e3014200742d589dd14b628947f685e50051005e001801d149e00745e38ff30545000e00e85cf138a293c4ee80730512007450280170b7a089416e80010c3a296c47882e51c5e000c14b89f103c608742af824514fe092a00ec52d00da029c13689fb0aa201b41158097003a157c19282dd014e08945c88b330b7a1744397872d0e6e1c2435a86ad0d9e011c5b7832707b63eca023cb330b7a011c3eb802c80db08ac04b801d0abe0c942d58557018a011c01685e7018614b403640c58186031429685e90aae16ac036cf4100d903164f580c38aae0d2c2968a9a816b158416a821d004223da04ccfd71ed1025e136833c811f2c2c5cb408b8f6a00b2041c17b043a0a9489b894b09fe0162033c5b10e79011e0bf84b1043a0cfc896821905863832013c09f228d003e2b084b3011d00367388e6d091637da004c5cb0c42012475d800d008e009c19a833700123ac400784b509ce3ad40989036801f1a5c006800902f23ac402385cb0186009c6c3814b02c20eb475a83e9033d00260238027001e3aec024800d0326052c3b58f2303121a5c004802d0bce18845e18eb5016a40dc1d8807f00ce1a5c2908049217e24946d5892c80cf06441c28838808f003c00680090c42019c0418f2303262f0c1ab80b5008e03fa041c067001a020c267808b0fca052a045c00d02f23ac4033915d02c1020e0068eb100ce3aec02485cb0c4234ec06284ef05f612cc77890c102a9019e75d8697001a003c1d6819307623c8c839813e801f00341988696801b3aec033800d0d2e18845698713001e0e9c0c98f2306f2009c00a814b01b5003e5698009001a1dac07a842d001d00fe6b589cf140a26dc5dd8a06801f21e407a841b0d2e148401690bf1349003634b89930d2e00341d9844501f6003c310803f1752361c2b580e2807f10347fd400d81160124004827f007e003404c807e807f3aec34b8009009235ac13190bf0c422f0c25a81010972042c3b58027082200fc5dc8521005a179c13f8879001a025c08281691b5642fc80887a6801b3aec02482a90c422f0c1318601096a0404085876b004e104401f800917723aec0c9815d213a04140068141010500fe0048bb91d760124045803f01f9042e02480090202133425c8263096a18845e18bb91d76064c045876b005a172c85b814b13ee04144bd88bd01fa0f0409a848f050e1bdc77c8297124d04163108bc301161a5c290804900121dac01685e70322351c10290bf1ad604146a7844f1b56268a082c3d91b56268207ec27f117a042c07e8e391c9204146e6410b84fe38dc7208dc9020b115c40840fd917a35d44984099813239141bf8e4881330e141c78e40812f057439f408b83de0026310809700923aec00480990116056403e4099812e3554202876b0b96026408681048133025c75d80fd099e35540a58099009240da07ec009081a026404b8ebb0092172c3108d3b1ac213bc0d385fd0c020b4c7ed836115a610cc6e59036801303f404b8697080a002207ec09901ea025c02981f30ed6172c09340f58faa0edc03f4099812e1dac2e58045024e07ca04bc097013203d407e80f904f6033c06586211d7641c45e1810b0e26044c1bc813e82273aec013874d02a9042e07f8ec90572049207fc07f04c618845e187d51de2253c85b814b070e05840a888c88133025c13080490505025e04b8143048602648c484cf0019026604b81430c421f742b18099086614e434b409981fe025e75d8049013217f4300824503c205640c9809702b61334080409780923aec0f0809902b2064c2fe8601048a172c04b814b0222044c2a38078812f078404c84b3096a05c40a380491d76056404e903702023aec0c981710b963e8c3a6810b082a04fc03f8097025d056e13380e282b312d425981710b9603dc7cd84e71a76195481b4147a0ee15b41aa8bd1024b41dc03f86970a321f5204cc62100020262066ca41147e287c2938a2c813307843b59189099e13340a380cd0132049403f862120e635142678ebb009205c4057801102ab052c81b409985aa02620a3c0e301ee098a092c621024a0dcc27a41258b960dec8c484cd024a1a340a38395071638920a3cd2d06fe34aa0a1c5fd20a905060e3876b03160be40b7413f80920edc1fe814b1d6a40da09ec76b0059000600081dc8273) (q (ReplayFast.packedGroup 6 0x1aac2c5862113960a5c03a813320b9024e00080851456296c048907714be3b4451c40919472260c5224089a0e60002042c00114722914839898280eb250451c80738aae0d2c53d406d9e2a3db46ae40658aa615445974049945a0124032803713fa28c43c489d480cb27544de80011472019434b8533146600dc14485b113fa28d42a885830ef6459c4d181e313d6019e01b82d5043a157c2b58f4880cb28b4024805183da28c2024c001001228e44de8a33006e27f403289d4806f0124000403380d6039a014c4c3097a2612013c2d71c42157c013821d228e05d421582ce804327f44ff845f140500560ca89d68023000402482ff13fe29044868e1f18222d040198c14801f28144ee8a5b1c522712001c0dd1e210006052806d0186000422f813e8003000c0078000800704d42f28001002200dc82080a08003422c0398015014a00a401b80010abe05bc00180db02b603d2001c0a5006e0054000816f00da000c09185b10e861bb42f686ab1a96430c2c780210209000e05285b1006e0054000816f0bda1aac03681230e861bb42af8d4b1856000c2c783431b5a00e41af842d00ed000e35580010052000c22f8074802b00540148146802b02940368037024629ec8158e9d0686005480286c71b5a0ba4033805101c5019e08080670319005609180150aba179c0e4806b07ee024c0cb4067802a019c03940298052422c05285b1006e038c2f491450141020e2e19078810315740e484ff0a9a083415d407582aa025c0ac8125063627fa033c0010c3a00ba01bc5511b59000e001820e802b00542708b6a802b04fc2b180a5002a061c09e8179051617a406185c5088e1d1c6d64015802a038c0628179006e2ddc7d680290166029404a80a100ce179c09e813f1e72107c6354037805209fc03a8179055633ac67385ed0d56029401b80a080eb09bc5bb815e804311446d6401581c6158c8808537025a0aac70d400591ee074c3e640018312020400a907f000208742af83251b5a0b5403a809b234a078c02580210fd240e40158d2503460614002818680eb020400a82df000236b42d68f4d014a01740bc807520f2042c08688f5024d020600a907f1c4e45f200ac001043a0b545a382cf002a451c8be81a104f2348c1558e2d029d005610e8b47051e0a44740841305aa0b3c2af83250102020c0c180150152032200ac0af002a1f42041c21d168e0a44740841305aa0b3c2af81ad21ea3acc0e491a4810308745a3829105aa0b3c74080cb013a43d40e1903880ef01ac0e483ee80eb036c03b811701f90096012828f1dde075458d90f480d307d469b40679b1a17b4355803781121d62014cb6b000201cc01b8067005212d430285f1010a020c277406780ce0004039800f8ac6003a033c0ff1b5a01a40f280370aba156401485e702fa02b201bc0eb00cd00a625a82d702fe00a403a80bf010242b4168854303be06e4390802b025600da040c2d702fe02fc25a80750b4a0a440ef80910101020e5d481ea80d300040534047869602b2014c17f005206cc0238091018e034406980d50046044c0758144808f0b5c0d98029008e03ac05f807500d206e4040d14f005501a616b81b300ea02fc00081df039206ac8a780b120fe3a0a023c029008e071c20c8112808f06cc03a82d7017e453c741903900560b440239045129100a616b806902fe06cc05f807b00ea0204048914f005102060d9817f05ae044c0ef861321a901d60dd81c303bd01a600081710bce00042b181871b5a13e4880818080cf0004039402980aa00ac3098046800b179c0d340018002089416b818f0abe158c013821d013e440408785371fae45f40408f7f055638147288d8b04aa073c2888d3f0052348c775807505f20672000c06700d200140bb80830c220002041c64d00ce00140bf816900d203a437b87510abe020c1e08629021627f4752814081d33be403380a5050e00140348f8b0abe008c2159146800b0b5c00280d9843a0b3a002cbbf00ce12d4456811905be06240bc8dad1a4a0a1c0528005021605f444b406780ce06cc0bf82d7043a136409982cf0122071c1f9862680cf04d46d6855100ce17942d682d70abe08746928325059e168c16f8431014a134c07b4067827e029409a81690bca03640bc849100cd036610e855f015612dc074843f0c4e03640cf411382fe06cc0f040f7822622e408b812e801f03dc00781871b5a0044052817b1fe903de6d68179220203dc0c384f900220314098813d00da110c5da4131826208942d68187061204d42f2816c81ef00446d6818709f205e48808dad014e3e04052401180220124044c089028d00466fc8119039a44a425a804905b606a40e0806901ee10b45dc8db30022052c0a88161031503de0e6912901ee189425a8ba9086e0fb407540ad8b5a02b2103d07f0a2a10ea102c9df0a4627720ffcdc30916374a038c37b00e101fe1c5807e83fb0e5403f41fb873201fa0fcc38900fd07de1c9807e83eb0e6c03f41ed88ce01fa0f5c48909bd07a6244844c805b129401641e1894e00b20efc4a900590776255802c83930f2401641c7879600b20c1c18300590716250802c83870f340164185830a00b20bfc17f005906ee224802c8373112c01641b3896200b20d8c4ad0059068e2b181a2835b1fcc58441a78b5a22ba0d1c2d5128d) (ReplayFast.packedGroup 6 0x3cc02080af00a2004400689670366077a006c3c103ba00340ff83d300b5004600980370052080c020802d01e602bc02882dd0756000c1e083b31c2e0ec401d8043033a051406b88ad0bfa06cc1228967001a0f4c487809b02da023c6f28010805306740098037028a00b41d58003078201141d983b10076050c02f80d71c5a06940ef8b6712ce00a470c405f808608940a2819700bd016e22b8a1e805b004c01b83b1076600ec016814300c100b600980370766385c1d5803b005a010c0a2819700ba057c2718e18805b01042b08045002600dc1d983b10076010c0ce81451c5a016c2cf811d00c60914772860109da0f040cb802d00da0042031c561028a010c0ce823900f601ac4b3805d0022130c70c405b8ac2031c2f987cd07de021c02d854b00f1016e08880c8808b004c01b83b3076200ec2ce80c70be217cc3e680450a920fba022c03b002600dc1d983ab000a010c04d804480a338b40cc8162808b000c1e0859d018e17c42d08e17028a03d448a8b7101be1e340af84e3053e005201bc19d026225ac2a880150042045c01b403b808600ec09680d1026217c42fa859b008a080487281d505a6016c1f18d9e808b00ec09685f501a2166c2f8804500a2018c0f981d505a60f946cf4063808600ec0289193008a350402dc13100060f04068859b025a17c42a6405181a2166c09685f100860644872840f03aa153201dc04500260eac1d983b1080a35540f981d903aa00ec2f885f30bea049c08e813900a20fbc0f481c880a3000c1e0854c8077011400981f303aa0ec41d983ab00b600ec83780510bfa180425991a480a3004c1d9804507560ec427a803b83e607540ec8e171aaa101404c8225028a00ec07080df02da02140a5805100fa01840018e1307820f540478d831cca46446e74051828a038402185fd220500ee0f981d503b200ec6ef805107ce367a028c5fd028a010c00183c1122900ee063859d03e607540eb8d55028a01f40308003078213541ea805101ea023c01d8e6880a3233c02840618ac20fe2028c145044a052c028405b80260ec40228d5507660eac11281450196033c079814b09ae13d4028c4dd00bd004e021805b00a2004c29c813080a3014429c812c80b7010c29c813100c1010e089812f01ca031c093804302ee2fb40288e17032a0ae408f4005800a076c02d88270226031c09d87cc80b705bc0bb850a800b076c4038113018e17c42fa8675000901460bb80f88087044c09780e5018e001e09380128007004c02181450076000c45b8be1000d000e0a280130086384c01d80511c2e03c41ff8003032e001e73e853f0a8a15248814003828a004c02180631c0a016c0018e7d0a92448c7278e69039e001c6fd8e2d1ba60a7c22b89d680c709ac021820880a3065c72f403b8026384c229803b06ca385a01dc043028a00ea021c0e5025d004e0318043086a385c0fd8e1b002602940b24013808610d470b81fb1c3602f400988d11cd5010e031868d028a01a403f8043017a014475c8e1680ff3b2c18240518d1a02f405b81f91c2e39cc7388e5b01f63c94229843b031a101c0a181028087018c0348e6b002607dc70b8e1b088a010c6db80510d8101a67588d651c2e033c15c816480c701fc030c0611c2e01a4083406186ee10d407483e107d601440308a4100c614e473f8d8b1cf2055c69f407f825e146408980c701d20c5c0a2811f1c2e2bac0b980e90bea17c403a817d07d609340cf807f1a7a062c698419f9cba062c73b417d836a10d470b40f981f23d0c346817c8317063425f818a833b051403a4197800636fa034c195017a0e8c0344195802607d469a40e981d234dc0fe8e6a81d302dc03f8d348127024c84880e882cb02f4709405193060142047c08f02b62cca0a9c16502a5057e07a815f0f7e28f201bc23d137d008601b8020801f00dc0074009806e081a000c009000100fe01b803e813300dc04c408f806e023a0b5c16b0001063601b8810831700dc82441898e2600020c3d05b0001061686c8000830700dc23841818a9e00020bec0370fd905ee01b877082f300dc4c34177806e20320bac715000105c601b8a0a82df00dc7bf405d806e017200cc037003105b601b851482bf00dc26d415b806e2c2a0accf230001055601b87bc82a300dc5a9414f806e0d3a0a3c0371ad5016601b8058828b3aec0004023806e008a0a0c03720fd04fe01b8b8a827b41dc00041358d2e0002098c5e3000104be7618000825b3af4000412b8bb20002093c621000104962eb8000823b174c00041138b9a0002087c037139d043601b8a04821700dc3db4105806e27f2080c03713f503fe01b8aca81fb00dc5ca40f7806e24b207ac03705fd03ae01b8bb081d300dc56840e58a660002071c0371649036e01b827e81ab00dc50140d3806e281a068c5e10001031e2ef8000818b00dc53340c3806e267205fc037160d02ce01b89e4816300dc5b240ad806e230a054c0370551029e01b891c814b039406782b8814300dc4ff409f83a2270c4d98097009216bc2e1809d20ae470c3a4409d800218845e1409793660b9404ac037136d024e01b908f210d01de2ae8076812306c42754061823a01845184085806e0b5481c8b5a80eb28e4522807508be295203ac00114b602145158a390696024483b8a5f0126179c0d891270e22))) (q (q (ReplayFast.packedGroup 6 0x362f2858700ea26cc0b589dc800b00144d940099daa271c0728038800b000c2908c3d13b9000e02f85e5000a078c0048003000e15444ee805f0bca00140f180090006001c2a88e430219000e00680030012017c00281e30bca006c09a80111c86004c202800e802716c4061913b1fd9004600281ef0012275400682d7026a008c02f800503c6179402a89dd12fa011c4e9400f83c6170c7218105001e0352003c0490b6217b443f86ab1fda001a007c2d5002205fc0b484bd1d3e2f22006c0090b62017c00281e30bca00342f682290d563fb44e6400d8026000c004805f000a078c2a885531fd6003c350800d0b860a247218e9301fa03ac05890bb0101003e2a880170026003c004806501c625e458940178026002402f800503c6179400b8555003a1a847498f070c11005e2d885ed04521aac7f6801d0f5602fa009c15500bd003e02f8155000a078c004801f00be179435581150d423a4c30485850b861a94071400d8d423a4c02f8ef70bfe1822001c00900be00140f18135030a044c2da800d000612d40d88013001e007c3508e931e123bdc0224013800600340c2859f00520012001c00d024e002402f800503c604d4001801305aa03ba009c1850b6a003c0094003830a049c03e811301760b7420281af200e000c00b4013824e007c3508e93216a3c22007c5e5001e007c355811502a1003e0c28113029e04fc09381590176054420d87f702b500360f780048013003c00489c3030a044c00281e300be27147a789c68013017c004809700250026004805f0032415c00640198012107c4dd400980be04d400480f50126388c009d0bf012a004c2b88ab520f1004e85f85e51d5215443ed8aba8013001420281ef09c2017c09a82d50026027c0048bed01b202343264013800a07bc16a8561080a017c09a80130082014c5e681f3014e0b4c1f5809e802700140f782d51fae0154009800503de02d409a80588027006c0028d551a4e07bc16a84051fae004c00c81611c5a196c06c4019822602e41d4886e802706242f9811303de0b542028d551fae3f4c1df90e501723bbc01281c480233bbc008804f00960692008c023005604a4888400580be179400880130b5a154400289b30b863c6a002c0110026001402f85ad0336148c2a880190bca253408b874f1236182200cc10f01a6170c09e80d5009a1d22009c10d00be00442f290bf0f5642fc02f85e513ba271451989ab1c523f04091897d003224ea008c05f007e0044002800f00be04142f2819b0a4615440aa810f01a60a240c4813d1a96035407b899120823bf408c801312ea022a008c00500be0b941028113030a0052007c09700bd0016002800f030a044c02f89bd136602544e388850e9e1c244e2912722b600e404489ba800b003c0c2811300be16c40088005005e00fc27c85510bca1b8c0f8403f821a0b944ee402f93be0b9406940118022006c00781850226049c09a8043005e02ec07a804900a236ec3a6803f0112457400b40518246113c09b4043801e004425985b1030a16d4093805f1dae39ea008c00f030a25f42d885b520f2017a007c01100a216c4021805f0b86003c09a805b20f20b7c013817080b7010c007801912f90146021800f00a2006482b405180a242fc02f808300210146021800f026a0b7c01380928087017c00880db0086179402882e500b501460a380c5030638ea021ced70b62004402f88ef022e3be40a38fec8023017c2f2801101b629d471d817b0aa21c344d9401180be29b400785e505ba00642af80650e463fa4137809b0022010c08740118022270a007c051026a017c4ed89391462270c09185e52082154400740518092014402f806100c624a408b80698aa225aa031c05f00a203dc030c06108be0282030c12308be38a44eb405180a2060c1378135132e026c0304051a17e017c2f28db900a2018c0bc8147018240c42a88a6e80a304d402f85e501fe415c0288ea880c704d402e8061812603d4711405f826a01d202ac01b080a04d42b087c301560d641b08055014e0b4a02dd0bf236a0252028d09715c1013625f80a08017072c005404589862902021c04d139901060298d40800702b4001403f82ba000a01dc12b000500de0928002806306cc099402d93de107c4f440299a4a193410e8d55037e352200dc0a90005004e2f991988023107c5584007a23e26ca002c1930141000e00980050262001c85f8003085a21e4290841b0a0e0672006d0bf0a0d00160218004800f000c0068113025e039406380db000d00360ce8003000a04c4290809d0c1e1794066800d1dae42fc613400d824e12e42618090800b000c0ce90bf007e25ac00a85511fed000e00281451c0a000c0068e2d002200a406f83fb02ee052432b814b029a044437581711a6637d472c8db504a203b4018801b036e10647344029801a010c0a28029029203742b740298086051402c802d005205340088003002600147028225028a05c46998e591c9a094407681cf00e218e47af8212805b010c0a2890e805300440068e2d05aa0362008c00d1c5a000c0a2816d028240ec7d280f501463b92006c1530007010c0a280590026000c0448003024e004c01b83b3007600340a184f4801b049c079804120de02ba001c013006e0ecc70b83b107560514022802d0006384c1e080290406) (ReplayFast.packedGroup 5 0x60038095217e15540c1800100ea25c44d94001937a00040de89c2800f001c0008069217e001c00680090002002c000800522aa07944b5400b9ae60012004c049000a078c001803b001e0024033800a80130024001800503c6003c000803b0022004c16e80bb13a627a42af8c2880271cf4495893b127211cc072893d021224d2008c00503c6019a004c003000a078c007801103ce0d2c44b82950236019c112800300760024005c5e70bd200c449540098002000c290834b07a2001401d80370dc61cf439185271b121abc35982710b0213ec0048057064e002c01689ef0e020a82004c9db0012277a008c00112d5003e0008521031e048c74e800f07a201cc52789f1083e006a007c001002a29ec1a181231d3a410486785e70d4e18d4033857713d2106c03b400d800e0004010400981ca11ca003d0bf000a001c0a38075021e170c14481050bca00140f1810d0aa2352c83c800901ed001e0018005000e01d40f18521001a277c7a8867f02aa26644ee89d500ea1794290852700ba274a006c003000a001c4ea80750bca42fc0f180e513ba29d42a8803914f624a47a9800985be009c0aa400780ea0b9401a830c800b00140038075001a390c002800700ea003417285e5000614844de89c51e9e0022006c095020a001c03a85e5000a0a2400680171a95003600380750bca0014009822502160414001803b0a420064007810d0696404c037871f01a6039401e8576800f0014001803b001a025400380f70032004400080d5012a08a405981810202107c290810d202637b200cc0950bd6154c0078012800f003400380178aa20432003c095031e001c008c58702d60432006c001000a000c0068011002e006449c40178002270c0ba87c5002d006600080110032154452740198002270c0c780070b0e05ac5274011801a42fc00280030076004400c801d02ce03944e389c50aa2069c8b385e7006626d200ec521138a15447b58dec80330034008800500060a247f686a90e06006401d80370d4a3e5c27240199fda3be40ba8049003215442b98741127500660ba90bf007608a400391050b0e01ac0b580e713e1004600185210022059c20f80e51376289c512897d0c6100460088049001a0014001801908be287a00cc5530032006e2a990bf0a421c9c0c3826f00ce45f47e58cb4803342fc00c91671369006611480070b0e05ac4f84011801a00140018011001a001400189bb12fa005a008d0bf007614842a98017137a004431787050242271200bcdaf007600462f38030801b000485f800301b600348aa89a8801b14846d5827303de3302002c00d0009003e07b80bb0201)) (q (ReplayFast.packedGroup 1 0x78c0038001132e000c03a89c51366025485f855122ce019c4da4003800e26f44e2800300160394004400b938e025c2df8551217e41e2004c983137d) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23600 : (runProg 6 (evenMask 217) (s23600,get4 s23600 0) p23600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23600 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4215 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5119 u20 20) u84 84),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z5773 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3209 126),(R (R Z7399 u16 16) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z194,Z4551,Z194,Z194⟩,⟨(R (R Z1231 u84 84) u120 120),Z5222,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2260 44),Z6146,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3506,Z7779,Z3506,Z3506⟩⟩,⟨⟨Z387,(R (R Z4803 u91 91) u106 106),Z387,Z387⟩,⟨(R Z1602 u91 91),(R (R Z5407 u90 90) u114 114),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6562 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3759⟩,⟨⟨Z638,(R Z5020 u106 106),Z638,Z638⟩,⟨Z1821,(R Z5558 u107 107),Z1821,Z1821⟩,⟨(R u57 Z2939 57),Z6987,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4279 u90 90) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R Z5140 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2046 56),Z5821,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3302 126),(R (R Z7458 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z288,(R (R Z4600 u107 107) u114 114),Z288,Z288⟩,⟨(R Z1363 u28 28),(R Z5276 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R (R Z6302 u16 16) u80 80),Z2339,Z2339⟩,Z3563⟩,⟨⟨Z456,(R Z4874 u107 107),Z456,Z456⟩,⟨(R Z1655 u80 80),(R Z5435 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2666,(R (R Z6749 u16 16) u80 80),Z2666,Z2666⟩,Z3828⟩,⟨⟨Z695,(R (R Z5062 u20 20) u84 84),Z695,Z695⟩,⟨Z1845,(R Z5612 u106 106),Z1845,Z1845⟩,⟨(R u121 Z2961 121),Z7055,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4340 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z7539,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z309 7),(R Z4691 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1472 u30 30),(R (R Z5330 u90 90) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2412,Z6359,Z2412,Z2412⟩,Z3611⟩,⟨⟨Z519,(R (R Z4920 u20 20) u84 84),Z519,Z519⟩,⟨(R u65 Z1704 65),(R (R Z5474 u91 91) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 (R u117 Z2749 117) 119),Z6850,(R u119 (R u117 Z2749 117) 119),(R u119 (R u117 Z2749 117) 119)⟩,Z3875⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z5670 u106 106),Z1871,Z1871⟩,⟨(R u57 Z3030 57),(R (R Z7173 u16 16) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4431 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5192 u20 20) u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u44 Z2244 44),Z6058,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3445,(R Z7695 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4760 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1554,(R Z5372 u90 90),Z1554,Z1554⟩,⟨Z2454,(R Z6454 u28 28),Z2454,Z2454⟩,Z3671⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4960 u91 91) u114 114),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1771,Z5513,Z1771,Z1771⟩,⟨(R u126 Z2818 126),Z6924,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3988 u90 90)⟩,⟨⟨Z859,(R (R (R Z5100 u20 20) u84 84) u91 91),Z859,Z859⟩,⟨Z1951,(R Z5718 u107 107),Z1951,Z1951⟩,⟨(R Z3121 u108 108),(R (R Z7298 u16 16) u80 80),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R (R Z4168 u20 20) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4223,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5125 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),(R Z5781 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3233 u55 55) u64 64),(R (R Z7428 u16 16) u80 80),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4560 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5241 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6178,Z2295,Z2295⟩,⟨Z3522,Z7825,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z418 65),(R Z4812 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R Z5419 u91 91),Z1606,Z1606⟩,⟨Z2582,Z6622,Z2582,Z2582⟩,Z3776⟩,⟨⟨Z647,(R Z5027 u107 107),Z647,Z647⟩,⟨(R u44 Z1826 44),Z5571,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u57 Z2943 57),(R Z6996 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4288 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z5146 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2058,Z5837,Z2058,Z2058⟩,⟨Z3317,(R (R Z7468 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z292,Z4624,Z292,Z292⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5296,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2346 u125 125),(R (R Z6318 u16 16) u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3569⟩,⟨⟨Z467,(R (R (R Z4906 u20 20) u84 84) u91 91),Z467,Z467⟩,⟨(R u1 Z1663 1),(R Z5442 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2671 56),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3833⟩,⟨⟨(R Z701 u80 80),(R (R Z5066 u20 20) u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1851,(R (R Z5619 u107 107) u114 114),Z1851,Z1851⟩,⟨Z2965,(R (R Z7073 u16 16) u80 80),Z2965,Z2965⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4367 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,(R (R Z5167 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u121 Z2126 121),Z5974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7547,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z319 71),(R Z4741 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1490,(R Z5339 u90 90),Z1490,Z1490⟩,⟨Z2430,Z6374,Z2430,Z2430⟩,Z3616⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4932,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1726,(R Z5487 u91 91),Z1726,Z1726⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6864,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,Z3879⟩,⟨⟨Z811,(R (R (R Z5086 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨(R u117 Z1905 117),(R Z5678 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3034 57),Z7207,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4447 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z5198 u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2248 44),Z6082,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3454,(R Z7738 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4766 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1571,(R (R Z5377 u90 90) u106 106),Z1571,Z1571⟩,⟨Z2488,(R Z6494 u28 28),Z2488,Z2488⟩,Z3679⟩,⟨⟨Z599,Z4966,Z599,Z599⟩,⟨Z1789,Z5531,Z1789,Z1789⟩,⟨(R u119 (R u117 Z2865 117) 119),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u119 (R u117 Z2865 117) 119),(R u119 (R u117 Z2865 117) 119)⟩,(R Z4012 u106 106)⟩,⟨⟨(R Z885 u20 20),(R (R Z5104 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1962,(R Z5741 u114 114),Z1962,Z1962⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7302 u16 16) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R (R Z5796 u107 107) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z3246 119),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4568 u106 106) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5258 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u46 46),Z6226,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3530⟩,⟨⟨(R u65 Z427 65),(R Z4853 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1633,(R Z5424 u91 91),Z1633,Z1633⟩,⟨Z2623,Z6654,Z2623,Z2623⟩,Z3783⟩,⟨⟨Z657,(R Z5042 u114 114),Z657,Z657⟩,⟨Z1831,Z5597,Z1831,Z1831⟩,⟨(R u57 Z2948 57),Z7010,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4311 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2071,(R Z5855 u114 114),Z2071,Z2071⟩,⟨Z3326,(R (R Z7481 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z296,Z4647,Z296,Z296⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5316 u90 90) u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2384 126),(R (R Z6327 u16 16) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3575⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4910 u20 20) u84 84),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u65 Z1689 65),(R Z5459 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2683 56),(R Z6829 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3860⟩,⟨⟨Z705,(R (R Z5072 u20 20) u84 84),Z705,Z705⟩,⟨Z1860,(R Z5632 u114 114),Z1860,Z1860⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7077 u16 16) u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4383 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),Z5994,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3386,(R Z7650 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4751 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1498 u125 125),(R Z5351 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2441,Z6402,Z2441,Z2441⟩,Z3620⟩,⟨⟨(R u44 Z550 44),(R Z4951 u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1739,(R (R Z5497 u91 91) u114 114),Z1739,Z1739⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6895,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3883⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,(R Z5696 u114 114),Z1924,Z1924⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7251 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4519 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u56 Z1191 56),(R Z5207 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2252 44),(R (R Z6110 u16 16) u80 80),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3489,(R Z7745 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z344 7),(R Z4775 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1582,(R (R Z5385 u90 90) u107 107),Z1582,Z1582⟩,⟨(R Z2504 u80 80),Z6510,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3729⟩,⟨⟨Z621,(R Z4973 u114 114),Z621,Z621⟩,⟨(R Z1813 u107 107),(R (R Z5542 u106 106) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2891 56),(R (R Z6940 u16 16) u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z4024⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5109 u20 20) u84 84) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1972,(R (R Z5759 u106 106) u107 107),Z1972,Z1972⟩,⟨(R u126 Z3201 126),Z7332,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4263 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R (R Z5136 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z5805 u107 107) u114 114),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R Z3260 u125 125),(R (R (R Z7450 u16 16) u28 28) u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z269,(R Z4592 u107 107),Z269,Z269⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5269 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2323,Z6271,Z2323,Z2323⟩,Z3545⟩,⟨⟨Z440,(R Z4866 u106 106),Z440,Z440⟩,⟨Z1641,(R Z5431 u91 91),Z1641,Z1641⟩,⟨(R u119 Z2645 119),(R (R Z6716 u16 16) u80 80),(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3789⟩,⟨⟨Z683,(R (R (R Z5058 u20 20) u84 84) u91 91),Z683,Z683⟩,⟨(R u44 Z1835 44),(R (R Z5608 u106 106) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2953 121),(R (R Z7038 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4332 u91 91) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1110,Z1110⟩,⟨(R Z2080 u120 120),Z5911,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3351,Z7517,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z304 7),Z4668,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1464,(R (R Z5320 u90 90) u91 91),Z1464,Z1464⟩,⟨Z2401,(R (R Z6342 u16 16) u80 80),Z2401,Z2401⟩,Z3594⟩,⟨⟨Z493,(R (R Z4914 u20 20) u84 84),Z493,Z493⟩,⟨(R u65 Z1698 65),(R (R Z5468 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6842 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1867,Z5646,Z1867,Z1867⟩,⟨(R u57 Z3020 57),(R Z7131 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4399 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,Z6010,Z2200,Z2200⟩,⟨Z3425,(R Z7688 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4756 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u126 Z1541 126),(R Z5366 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2450 u107 107),Z6426,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3645⟩,⟨⟨Z575,(R Z4955 u91 91),Z575,Z575⟩,⟨(R (R Z1762 u106 106) u114 114),Z5509,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u62 Z2790 62),Z6918,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3976⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R Z5710 u106 106),Z1937,Z1937⟩,⟨Z3115,(R (R Z7293 u16 16) u80 80),Z3115,Z3115⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨Z189,Z4528,Z189,Z189⟩,⟨Z1210,(R (R Z5213 u91 91) u107 107),Z1210,Z1210⟩,⟨(R u44 Z2256 44),Z6126,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3500,(R Z7752 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4790 u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1594,(R Z5396 u90 90),Z1594,Z1594⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩,⟨⟨Z629,Z4990,Z629,Z629⟩,⟨(R Z1817 u107 107),(R Z5550 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z6974,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,Z4055⟩,⟨⟨(R Z938 u20 20),(R (R Z5115 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1976,(R Z5766 u106 106),Z1976,Z1976⟩,⟨(R u126 Z3205 126),(R Z7356 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4195 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4216 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5120 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),(R (R Z5774 u106 106) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7405 u16 16) u80 80),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4555 u106 106) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5227,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2261 44),Z6150,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3517,Z7798,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4804 u91 91) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1603,(R Z5410 u90 90),Z1603,Z1603⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3762⟩,⟨⟨Z641,(R Z5021 u107 107),Z641,Z641⟩,⟨Z1822,Z5559,Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z6992 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4280 u90 90) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R (R Z5141 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u56 Z2047 56),(R Z5823 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),(R (R Z7459 u16 16) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z289,(R Z4619 u107 107),Z289,Z289⟩,⟨(R Z1364 u28 28),(R Z5278 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z6306 u16 16) u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3564⟩,⟨⟨Z459,Z4887,Z459,Z459⟩,⟨(R Z1656 u80 80),(R Z5436 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2667 56),Z6756,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3829⟩,⟨⟨Z696,(R (R (R Z5063 u20 20) u84 84) u106 106),Z696,Z696⟩,⟨Z1847,(R Z5615 u106 106),Z1847,Z1847⟩,⟨(R u121 Z2962 121),(R (R Z7068 u16 16) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4343 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z7540,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z316 7),Z4704,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1479,(R Z5332 u90 90),Z1479,Z1479⟩,⟨Z2413,(R Z6362 u28 28),Z2413,Z2413⟩,Z3613⟩,⟨⟨(R Z540 u91 91),(R Z4922 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1712,(R (R (R Z5475 u91 91) u107 107) u114 114),Z1712,Z1712⟩,⟨(R u117 Z2755 117),Z6856,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3876⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,(R Z5671 u106 106),Z1899,Z1899⟩,⟨(R u57 Z3031 57),(R Z7178 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5193 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2245 44),Z6074,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3446,Z7699,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4761 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1557,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1557,Z1557⟩,⟨(R u44 Z2459 44),Z6471,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3672⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4961 u91 91),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1773,Z5514,Z1773,Z1773⟩,⟨(R u119 (R u117 Z2862 117) 119),Z6926,(R u119 (R u117 Z2862 117) 119),(R u119 (R u117 Z2862 117) 119)⟩,(R Z3992 u91 91)⟩,⟨⟨Z864,(R (R (R Z5101 u20 20) u84 84) u91 91),Z864,Z864⟩,⟨Z1954,(R (R Z5719 u107 107) u114 114),Z1954,Z1954⟩,⟨(R Z3123 u108 108),(R (R Z7299 u16 16) u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4227,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R Z5126 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2012 71),(R Z5788 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3234 u64 64),(R (R (R Z7434 u16 16) u28 28) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4563 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),Z5246,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z6202,Z2310,Z2310⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R Z4839 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5420 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z6634,Z2585,Z2585⟩,Z3778⟩,⟨⟨Z649,(R Z5030 u114 114),Z649,Z649⟩,⟨(R u44 Z1827 44),(R Z5576 u114 114),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2944 57),(R Z6999 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4291 u90 90) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5147 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2061,(R Z5841 u114 114),Z2061,Z2061⟩,⟨Z3318,(R (R Z7474 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z293,(R Z4627 u114 114),Z293,Z293⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5301 u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2347 u125 125),(R (R Z6322 u16 16) u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3570⟩,⟨⟨Z477,(R (R Z4907 u20 20) u84 84),Z477,Z477⟩,⟨(R u1 Z1666 1),(R (R Z5445 u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2672 56),(R (R Z6785 u16 16) u80 80),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3854⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5067 u20 20) u84 84) u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1854,(R Z5624 u107 107),Z1854,Z1854⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4371,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R (R Z5170 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z5978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z320 71),(R Z4742 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1495 u125 125),(R Z5341 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2431,Z6378,Z2431,Z2431⟩,Z3617⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4936,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1729,(R Z5492 u91 91),Z1729,Z1729⟩,⟨(R u117 Z2764 117),Z6867,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3880⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),(R Z5679 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3045 121),Z7209,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4153 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z163,Z4467,Z163,Z163⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5200 u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u44 Z2249 44),Z6083,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3455,(R Z7741 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4767 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1577,(R (R Z5380 u90 90) u106 106),Z1577,Z1577⟩,⟨(R Z2501 u108 108),(R Z6495 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3691⟩,⟨⟨Z602,(R Z4970 u107 107),Z602,Z602⟩,⟨Z1790,Z5534,Z1790,Z1790⟩,⟨(R u119 (R u117 Z2866 117) 119),(R (R Z6937 u16 16) u80 80),(R u119 (R u117 Z2866 117) 119),(R u119 (R u117 Z2866 117) 119)⟩,(R Z4014 u107 107)⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1963,Z5752,Z1963,Z1963⟩,⟨(R u62 Z3181 62),Z7308,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4251,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u53 53),(R (R Z5130 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5800 u107 107),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3247,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3247,Z3247⟩⟩,⟨⟨Z247,(R Z4584 u106 106),Z247,Z247⟩,⟨(R (R Z1282 u90 90) u91 91),Z5261,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2319 u46 46),(R (R Z6234 u16 16) u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R Z4859 u106 106) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1634,(R (R Z5425 u91 91) u114 114),Z1634,Z1634⟩,⟨Z2629,Z6666,Z2629,Z2629⟩,Z3784⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5046 u114 114),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u44 Z1832 44),Z5600,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2949 121),Z7016,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4315 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),Z1103,Z1103⟩,⟨Z2074,(R Z5856 u114 114),Z2074,Z2074⟩,⟨Z3333,(R (R Z7486 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z297,Z4648,Z297,Z297⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R (R Z6330 u16 16) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u65 Z1692 65),(R Z5463 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,(R Z6839 u28 28),Z2700,Z2700⟩,Z3861⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1863,Z5636,Z1863,Z1863⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7089,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4384 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2194 44),Z5998,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3388,Z7654,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1530 126),(R (R Z5353 u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2443,Z6406,Z2443,Z2443⟩,Z3633⟩,⟨⟨(R u44 Z555 44),(R Z4952 u91 91),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1751,(R (R Z5498 u91 91) u114 114),Z1751,Z1751⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6905,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,⟨Z3102,(R Z7254 u28 28),Z3102,Z3102⟩,(R (R Z4159 u20 20) u84 84)⟩⟩,⟨⟨⟨Z182,Z4523,Z182,Z182⟩,⟨(R u56 Z1197 56),(R Z5208 u91 91),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2253 44),Z6114,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3491,(R Z7746 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z361 71),Z4779,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1583,(R (R Z5389 u90 90) u107 107),Z1583,Z1583⟩,⟨(R (R Z2505 u80 80) u108 108),Z6514,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3733⟩,⟨⟨Z623,Z4977,Z623,Z623⟩,⟨Z1814,(R Z5543 u106 106),Z1814,Z1814⟩,⟨(R u56 Z2894 56),(R (R Z6941 u16 16) u80 80),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z4042⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5110 u20 20) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1973,(R (R Z5760 u106 106) u107 107),Z1973,Z1973⟩,⟨(R u126 Z3202 126),Z7338,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4188 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4271 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R (R Z5137 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,(R (R Z5806 u107 107) u114 114),Z2030,Z2030⟩,⟨(R u126 Z3291 126),(R (R (R Z7451 u16 16) u28 28) u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z270,(R Z4595 u107 107),Z270,Z270⟩,⟨(R Z1312 u28 28),(R Z5270 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2325,Z6286,Z2325,Z2325⟩,Z3546⟩,⟨⟨Z450,(R Z4867 u106 106),Z450,Z450⟩,⟨Z1643,(R Z5432 u91 91),Z1643,Z1643⟩,⟨(R u119 Z2646 119),Z6726,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3823⟩,⟨⟨Z684,(R (R Z5059 u20 20) u84 84),Z684,Z684⟩,⟨(R u44 Z1836 44),(R Z5609 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2955 121),Z7041,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4335 u91 91) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1114,Z1114⟩,⟨(R Z2081 u120 120),(R Z5915 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3352,Z7520,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z305 7),Z4671,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5321 u90 90) u91 91) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2402,Z6350,Z2402,Z2402⟩,Z3595⟩,⟨⟨Z503,(R (R (R Z4915 u20 20) u84 84) u114 114),Z503,Z503⟩,⟨(R u65 Z1700 65),(R (R Z5471 u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6843 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1868 u108 108),(R (R Z5663 u106 106) u107 107),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z3021 57),Z7143,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4419,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5182 u20 20) u84 84) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z6018,Z2207,Z2207⟩,⟨Z3427,(R Z7689 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4757 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1542 126),(R (R Z5367 u90 90) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2451,Z6430,Z2451,Z2451⟩,Z3647⟩,⟨⟨Z580,(R (R Z4957 u91 91) u107 107),Z580,Z580⟩,⟨(R (R Z1763 u106 106) u114 114),Z5510,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u62 Z2792 62),Z6920,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1948 u46 46),(R (R Z5711 u106 106) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z3118 u108 108),(R (R Z7294 u16 16) u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4531 u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1222,(R Z5214 u91 91),Z1222,Z1222⟩,⟨(R u44 Z2257 44),(R Z6130 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3501,(R Z7754 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z367 71),(R Z4797 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1595,(R Z5402 u90 90),Z1595,Z1595⟩,⟨(R u57 Z2515 57),(R Z6542 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3739⟩,⟨⟨Z631,(R (R Z5012 u106 106) u107 107),Z631,Z631⟩,⟨Z1818,(R Z5552 u107 107),Z1818,Z1818⟩,⟨(R (R u56 Z2904 56) u64 64),Z6975,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4056⟩,⟨⟨(R Z940 u20 20),(R (R Z5116 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R Z5767 u106 106),Z1977,Z1977⟩,⟨(R u126 Z3206 126),(R Z7359 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4219 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5121 u20 20) u84 84) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5777 u106 106) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4556 u106 106) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5233,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2262 44),Z6162,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3519,Z7801,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z398 1),(R Z4806 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1604 u91 91),(R Z5417 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,Z3763⟩,⟨⟨Z644,(R Z5022 u107 107),Z644,Z644⟩,⟨(R u44 Z1823 44),(R Z5560 u114 114),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1076,Z1076⟩,⟨Z2052,(R Z5826 u114 114),Z2052,Z2052⟩,⟨(R u126 Z3306 126),(R (R Z7461 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z290,(R Z4620 u107 107),Z290,Z290⟩,⟨(R Z1365 u28 28),(R Z5280 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),(R (R (R Z6310 u16 16) u28 28) u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3566⟩,⟨⟨Z461,(R (R Z4904 u20 20) u84 84),Z461,Z461⟩,⟨(R Z1658 u80 80),(R (R Z5437 u91 91) u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2668,Z6758,Z2668,Z2668⟩,Z3830⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1848,(R Z5616 u106 106),Z1848,Z1848⟩,⟨(R u121 Z2963 121),(R (R Z7070 u16 16) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4344 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1124,Z1124⟩,⟨(R u57 Z2091 57),Z5966,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,Z7541,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z317 7),Z4732,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1485,(R Z5333 u90 90),Z1485,Z1485⟩,⟨Z2415,(R Z6363 u28 28),Z2415,Z2415⟩,Z3614⟩,⟨⟨(R Z541 u107 107),Z4929,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1723,(R (R Z5479 u91 91) u107 107),Z1723,Z1723⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6858,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,Z3877⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R Z5673 u107 107),Z1902,Z1902⟩,⟨(R u57 Z3032 57),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨Z141,Z4439,Z141,Z141⟩,⟨(R u71 Z1169 71),(R Z5194 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2246 44),Z6078,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3451,(R Z7733 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z334,(R (R (R Z4762 u20 20) u84 84) u114 114),Z334,Z334⟩,⟨Z1560,(R (R Z5374 u90 90) u106 106),Z1560,Z1560⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6486,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4964 u91 91),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1787,(R Z5515 u114 114),Z1787,Z1787⟩,⟨(R u119 (R u117 Z2863 117) 119),(R (R Z6932 u16 16) u80 80),(R u119 (R u117 Z2863 117) 119),(R u119 (R u117 Z2863 117) 119)⟩,Z3995⟩,⟨⟨Z882,(R (R Z5102 u20 20) u84 84),Z882,Z882⟩,⟨Z1957,(R Z5732 u114 114),Z1957,Z1957⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7300 u16 16) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5127 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5790 u107 107) u114 114),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R Z3235 u55 55) u64 64),(R (R Z7438 u16 16) u80 80),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4564 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5248 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z6206,Z2313,Z2313⟩,Z3527⟩,⟨⟨(R u65 Z422 65),(R Z4840 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5421 u91 91) u106 106),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2586,Z6642,Z2586,Z2586⟩,Z3780⟩,⟨⟨Z651,Z5035,Z651,Z651⟩,⟨Z1828,Z5580,Z1828,Z1828⟩,⟨(R u57 Z2946 57),Z7001,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4296 u90 90),Z35,Z35⟩,⟨Z1088,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1088,Z1088⟩,⟨Z2067,(R Z5842 u114 114),Z2067,Z2067⟩,⟨Z3321,(R (R Z7476 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z294,(R Z4628 u114 114),Z294,Z294⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5313 u90 90) u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u126 Z2377 126),(R (R Z6325 u16 16) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572⟩,⟨⟨(R Z487 u90 90),(R (R Z4908 u20 20) u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u1 Z1672 1),(R Z5453 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2677 56),(R (R Z6786 u16 16) u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3858⟩,⟨⟨Z703,(R (R Z5068 u20 20) u84 84),Z703,Z703⟩,⟨Z1856,(R Z5626 u114 114),Z1856,Z1856⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7075 u16 16) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R (R Z5171 u20 20) u84 84),Z1128,Z1128⟩,⟨(R (R Z2131 u106 106) u107 107),Z5986,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3384,(R Z7643 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z321 71),Z4749,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1496 u125 125),(R (R Z5342 u90 90) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2435,Z6382,Z2435,Z2435⟩,Z3618⟩,⟨⟨Z546,(R (R Z4946 u90 90) u114 114),Z546,Z546⟩,⟨Z1734,(R Z5493 u91 91),Z1734,Z1734⟩,⟨(R (R u117 Z2770 117) u125 125),Z6876,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3881⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1914 117),Z5691,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3046 121),Z7210,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4515 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5201 u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u44 Z2250 44),Z6094,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3456,(R Z7742 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z340 7),Z4772,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1578,(R (R Z5381 u90 90) u106 106),Z1578,Z1578⟩,⟨(R (R Z2502 u80 80) u108 108),Z6502,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3713⟩,⟨⟨Z609,Z4971,Z609,Z609⟩,⟨Z1792,Z5540,Z1792,Z1792⟩,⟨(R u119 Z2868 119),(R (R Z6938 u16 16) u80 80),(R u119 Z2868 119),(R u119 Z2868 119)⟩,(R Z4016 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5107 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,(R (R Z5754 u106 106) u107 107),Z1966,Z1966⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7309,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4255 u90 90) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u53 53),(R (R Z5131 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2021 71),(R Z5801 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z3255 119),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z267,(R Z4587 u106 106),Z267,Z267⟩,⟨Z1296,(R Z5262 u114 114),Z1296,Z1296⟩,⟨(R Z2320 u46 46),Z6245,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3533⟩,⟨⟨(R u65 Z430 65),(R Z4861 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R Z5426 u91 91),Z1637,Z1637⟩,⟨(R Z2634 u55 55),Z6682,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3786⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5056,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u44 Z1833 44),(R Z5602 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2951 121),Z7024,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4319 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1105,Z1105⟩,⟨(R Z2077 u120 120),(R Z5862 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3335,(R Z7512 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z298,(R Z4651 u114 114),Z298,Z298⟩,⟨Z1447,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1447,Z1447⟩,⟨(R u126 Z2390 126),(R (R Z6331 u16 16) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3591⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1694 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6840 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3862⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1865 u108 108),Z5637,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3018,(R Z7128 u28 28),Z3018,Z3018⟩,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5177 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2196 44),Z6002,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3413,Z7657,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1535 126),(R (R Z5354 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2448 u107 107),Z6418,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3642⟩,⟨⟨(R u44 Z561 44),(R Z4953 u91 91),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5502 u91 91),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6909,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3885⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R (R Z5708 u106 106) u107 107),Z1928,Z1928⟩,⟨Z3104,Z7258,Z3104,Z3104⟩,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨Z185,Z4524,Z185,Z185⟩,⟨(R u56 Z1198 56),(R Z5209 u91 91),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u44 Z2254 44),Z6118,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3495,(R Z7749 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z363 71),Z4782,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1588,(R Z5390 u90 90),Z1588,Z1588⟩,⟨(R (R Z2506 u80 80) u108 108),Z6526,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3735⟩,⟨⟨Z625,Z4978,Z625,Z625⟩,⟨(R Z1815 u107 107),(R Z5544 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2897 56),Z6953,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5113 u20 20) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1974,(R (R Z5762 u106 106) u114 114),Z1974,Z1974⟩,⟨(R u126 Z3203 126),(R Z7353 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4275 u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u56 Z2042 56),(R Z5816 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3293 126),(R (R Z7455 u16 16) u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z285,(R Z4596 u107 107),Z285,Z285⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5271 u106 106) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,(R (R Z6294 u16 16) u80 80),Z2334,Z2334⟩,Z3547⟩,⟨⟨Z452,(R Z4869 u107 107),Z452,Z452⟩,⟨Z1650,(R (R Z5433 u91 91) u106 106),Z1650,Z1650⟩,⟨(R u119 Z2658 119),(R (R Z6733 u16 16) u80 80),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3826⟩,⟨⟨Z686,(R (R Z5060 u20 20) u84 84),Z686,Z686⟩,⟨Z1837,(R Z5610 u106 106),Z1837,Z1837⟩,⟨(R u121 Z2956 121),Z7044,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4336 u91 91) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1118,Z1118⟩,⟨(R Z2082 u120 120),Z5947,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3353,(R Z7525 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z307 7),Z4672,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1470 u30 30),(R (R Z5326 u90 90) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z6354,Z2404,Z2404⟩,Z3596⟩,⟨⟨Z514,(R (R Z4916 u20 20) u84 84),Z514,Z514⟩,⟨(R u65 Z1701 65),(R (R Z5472 u91 91) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6845 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3873⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1869 u108 108),(R Z5665 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z3022 57),Z7158,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4423,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2215,Z6022,Z2215,Z2215⟩,⟨Z3428,(R Z7690 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1546 126),(R Z5368 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2452 u107 107),Z6442,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3649⟩,⟨⟨Z586,(R Z4958 u91 91),Z586,Z586⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5511 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6921,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5096 u20 20) u84 84) u91 91) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),(R Z5712 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3119,(R (R Z7295 u16 16) u80 80),Z3119,Z3119⟩,(R (R (R Z4166 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4532 u114 114),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1229 u84 84),(R (R Z5216 u91 91) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2258 44),Z6138,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3503,(R Z7756 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z370 71),(R Z4798 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1600 u91 91),(R (R Z5403 u90 90) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2521 57),(R Z6546 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3741⟩,⟨⟨Z632,(R Z5013 u106 106),Z632,Z632⟩,⟨Z1819,(R (R Z5553 u107 107) u114 114),Z1819,Z1819⟩,⟨(R u57 Z2936 57),Z6976,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4059 u90 90)⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z5768 u106 106) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3207 126),Z7365,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4220 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5122 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2007 71),(R (R Z5778 u106 106) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3232 u55 55) u64 64),(R (R Z7417 u16 16) u80 80),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4559 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z5234,Z1235,Z1235⟩,⟨(R u44 Z2267 44),(R (R Z6174 u16 16) u80 80),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3521,Z7810,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z415 65),(R Z4808 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1605 u91 91),(R Z5418 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2581,Z6610,Z2581,Z2581⟩,Z3775⟩,⟨⟨Z646,(R (R Z5023 u107 107) u114 114),Z646,Z646⟩,⟨Z1825,Z5565,Z1825,Z1825⟩,⟨(R u57 Z2942 57),(R Z6995 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4284 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z5143 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2057,(R Z5827 u114 114),Z2057,Z2057⟩,⟨(R Z3315 u120 120),(R (R Z7462 u16 16) u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z291,Z4623,Z291,Z291⟩,⟨Z1439,(R Z5283 u107 107),Z1439,Z1439⟩,⟨(R Z2345 u125 125),(R (R Z6314 u16 16) u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3568⟩,⟨⟨Z462,(R (R (R Z4905 u20 20) u84 84) u90 90),Z462,Z462⟩,⟨Z1659,(R Z5438 u91 91),Z1659,Z1659⟩,⟨Z2669,(R (R Z6764 u16 16) u80 80),Z2669,Z2669⟩,Z3832⟩,⟨⟨(R Z700 u80 80),(R (R Z5065 u20 20) u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1850,(R Z5618 u107 107),Z1850,Z1850⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7072 u16 16) u28 28) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4347 u91 91) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R (R Z5970 u16 16) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z7546,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4733 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1487,(R (R Z5334 u90 90) u114 114),Z1487,Z1487⟩,⟨Z2429,Z6370,Z2429,Z2429⟩,Z3615⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4931 u114 114),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1724,(R (R Z5480 u91 91) u107 107),Z1724,Z1724⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6861,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,Z3878⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1903 117),(R (R Z5674 u107 107) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3033 57),(R (R Z7196 u16 16) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨Z152,Z4443,Z152,Z152⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5195 u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u44 Z2247 44),Z6079,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3452,(R Z7735 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4763 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1566,(R (R Z5375 u90 90) u106 106),Z1566,Z1566⟩,⟨Z2482,(R Z6493 u28 28),Z2482,Z2482⟩,Z3677⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4965 u91 91),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1788,Z5516,Z1788,Z1788⟩,⟨(R u119 (R u117 Z2864 117) 119),(R (R Z6934 u16 16) u80 80),(R u119 (R u117 Z2864 117) 119),(R u119 (R u117 Z2864 117) 119)⟩,Z3999⟩,⟨⟨Z884,(R (R Z5103 u20 20) u84 84),Z884,Z884⟩,⟨Z1959,(R Z5738 u114 114),Z1959,Z1959⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7301 u16 16) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4181 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4231 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1025,Z1025⟩,⟨(R u71 Z2016 71),(R Z5794 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z3245 119),(R (R (R Z7444 u16 16) u28 28) u80 80),(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4567 u106 106) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5249 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),Z6222,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3528⟩,⟨⟨(R u65 Z424 65),Z4842,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5422 u91 91) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6646,Z2613,Z2613⟩,Z3782⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨(R u44 Z1829 44),Z5586,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2947 57),Z7003,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4308 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5149 u20 20) u84 84) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2069,Z5852,Z2069,Z2069⟩,⟨Z3325,(R (R Z7477 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z295,Z4644,Z295,Z295⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5314 u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),(R (R Z6326 u16 16) u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3574⟩,⟨⟨(R Z488 u106 106),(R (R Z4909 u20 20) u84 84),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u1 Z1675 1),(R (R Z5458 u91 91) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2678 56),(R (R Z6787 u16 16) u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3859⟩,⟨⟨(R Z704 u80 80),(R (R Z5071 u20 20) u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1857,Z5627,Z1857,Z1857⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7076 u16 16) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4379,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5172 u20 20) u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2151 44),(R Z5990 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3385,(R Z7649 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z322 71),Z4750,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1497 u125 125),(R Z5344 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2437,Z6394,Z2437,Z2437⟩,Z3619⟩,⟨⟨Z548,(R Z4950 u90 90),Z548,Z548⟩,⟨Z1735,(R (R Z5494 u91 91) u114 114),Z1735,Z1735⟩,⟨Z2772,(R (R Z6886 u16 16) u80 80),Z2772,Z2772⟩,Z3882⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R Z5693 u114 114),Z1919,Z1919⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4516 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1182,(R (R Z5202 u90 90) u114 114),Z1182,Z1182⟩,⟨(R u44 Z2251 44),Z6103,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3458,(R Z7743 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z341 7),(R Z4774 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1581,(R (R Z5382 u90 90) u107 107),Z1581,Z1581⟩,⟨(R (R Z2503 u80 80) u108 108),Z6506,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3716⟩,⟨⟨Z620,Z4972,Z620,Z620⟩,⟨Z1794,Z5541,Z1794,Z1794⟩,⟨(R (R u119 Z2876 119) u120 120),(R (R Z6939 u16 16) u80 80),(R (R u119 Z2876 119) u120 120),(R (R u119 Z2876 119) u120 120)⟩,Z4020⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5108 u20 20) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1971,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1971,Z1971⟩,⟨(R u126 Z3200 126),Z7314,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4186 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4259 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5132 u20 20) u84 84) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5802 u107 107) u114 114),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z3257 119),(R (R (R Z7448 u16 16) u28 28) u80 80),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z268,(R Z4588 u106 106),Z268,Z268⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5268 u106 106) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2321,Z6247,Z2321,Z2321⟩,Z3534⟩,⟨⟨(R u65 Z431 65),(R (R Z4862 u106 106) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,(R Z5430 u91 91),Z1639,Z1639⟩,⟨(R Z2635 u55 55),Z6702,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3787⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1834,Z5607,Z1834,Z1834⟩,⟨(R u121 Z2952 121),Z7037,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4331 u91 91) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1108,Z1108⟩,⟨(R Z2079 u120 120),Z5883,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3341,Z7514,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z302 7),(R Z4652 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1461,(R (R Z5319 u90 90) u91 91),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R (R Z6338 u16 16) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3593⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4913 u20 20) u84 84),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u65 Z1695 65),(R (R (R Z5467 u91 91) u106 106) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6841 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3864⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1866 u108 108),(R Z5642 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3019 57),(R Z7130 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4137 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4391,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5178 u20 20) u84 84) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2198 44),Z6006,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3422,Z7673,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4754 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1536 126),(R (R Z5363 u90 90) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u107 107),Z6422,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3644⟩,⟨⟨Z574,(R Z4954 u91 91),Z574,Z574⟩,⟨(R Z1760 u106 106),(R Z5508 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 Z2789 62),Z6911,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R Z5709 u106 106),Z1931,Z1931⟩,⟨Z3106,Z7262,Z3106,Z3106⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4527,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1203 u20 20),(R (R Z5212 u91 91) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2255 44),Z6122,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3498,(R Z7751 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4789 u90 90) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1589,(R (R Z5391 u90 90) u114 114),Z1589,Z1589⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩,Z3737⟩,⟨⟨Z628,Z4989,Z628,Z628⟩,⟨(R Z1816 u107 107),(R (R Z5545 u106 106) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z6973,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z917,(R (R Z5114 u20 20) u84 84),Z917,Z917⟩,⟨Z1975,(R Z5763 u106 106),Z1975,Z1975⟩,⟨(R u126 Z3204 126),(R Z7354 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4276 u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2044 56),(R Z5817 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3294 126),(R (R Z7456 u16 16) u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z287,(R (R Z4599 u107 107) u114 114),Z287,Z287⟩,⟨Z1358,(R Z5272 u106 106),Z1358,Z1358⟩,⟨Z2336,(R (R Z6298 u16 16) u80 80),Z2336,Z2336⟩,Z3550⟩,⟨⟨Z453,(R (R Z4870 u107 107) u114 114),Z453,Z453⟩,⟨Z1654,(R (R Z5434 u91 91) u107 107),Z1654,Z1654⟩,⟨Z2663,Z6739,Z2663,Z2663⟩,Z3827⟩,⟨⟨Z687,(R (R Z5061 u20 20) u84 84),Z687,Z687⟩,⟨(R u44 Z1838 44),(R (R Z5611 u106 106) u114 114),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2957 121),Z7047,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4339 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),Z1119,Z1119⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z308 7),(R Z4688 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1471 u30 30),(R Z5327 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2407,Z6358,Z2407,Z2407⟩,Z3610⟩,⟨⟨Z515,(R (R Z4919 u20 20) u84 84),Z515,Z515⟩,⟨(R u65 Z1703 65),(R (R Z5473 u91 91) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 (R u117 Z2748 117) 119),(R Z6846 u28 28),(R u119 (R u117 Z2748 117) 119),(R u119 (R u117 Z2748 117) 119)⟩,Z3874⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1870 u108 108),(R (R Z5666 u106 106) u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z3029 57),Z7160,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5186 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2243 44),Z6046,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3441,(R Z7694 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R Z5371 u90 90),Z1553,Z1553⟩,⟨(R Z2453 u107 107),Z6450,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3651⟩,⟨⟨(R Z593 u80 80),(R Z4959 u91 91),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1768,(R Z5512 u107 107),Z1768,Z1768⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6922 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3983⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1950 u46 46),(R Z5715 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z3120 u108 108),(R (R (R Z7297 u16 16) u28 28) u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R (R Z4167 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4548,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5221 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2259 44),Z6142,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3505,(R Z7757 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z386 u80 80),(R Z4802 u91 91),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1601 u91 91),(R (R Z5406 u90 90) u114 114),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6558 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756⟩,⟨⟨Z635,(R Z5019 u106 106),Z635,Z635⟩,⟨(R u44 Z1820 44),(R Z5557 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2938 57),Z6979,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4060 u90 90)⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5772 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3208 126),Z7383,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23600 ok23600)
