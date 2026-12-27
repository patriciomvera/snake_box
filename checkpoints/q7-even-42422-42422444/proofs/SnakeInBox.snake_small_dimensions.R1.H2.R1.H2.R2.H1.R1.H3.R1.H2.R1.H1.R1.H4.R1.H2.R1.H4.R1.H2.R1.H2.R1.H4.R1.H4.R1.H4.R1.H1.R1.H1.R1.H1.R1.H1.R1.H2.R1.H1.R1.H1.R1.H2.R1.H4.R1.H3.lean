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
private def s33350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695634010123) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 17046683700) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 9371981927318366765128) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023635) (lf 7453232287984164061210) (lf 2023635) (lf 2023635))) (node (node (lf 9740205143287027277830) (lf 102258474123275) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926672416805) (lf 139653412798566) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 6051162634893771505672) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 1044936280029069354) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 10200973336) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 1117002666804314164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967193) (lf 8191246156226359771144) (lf 8120967193) (lf 8120967193)) (lf 3440941)) (node (node (lf 18143619751945) (lf 8043555121041219354652) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557171377) (lf 7379562422871689527354) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095056) (lf 7231817312605183361044) (lf 123709958095056) (lf 123709958095056)) (lf 3178841))) (node (node (node (lf 1204357) (lf 1008892084880637963) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 12482953274) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 1117012562409111636) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798647) (lf 7674737332057157451802) (lf 7986798647) (lf 7986798647))) (node (node (lf 1663115) (lf 119852807667723) (lf 1663115) (lf 1663115)) (node (lf 846773498580123812) (lf 8043618180232095678508) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510223439) (lf 828744803935240200) (lf 6510223439) (lf 6510223439)) (node (lf 3162383) (lf 891817192172601406) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 1008889885857595416) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 1117012562409111604) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 7453151215494289850380) (lf 121510733373595) (lf 121510733373595)) (lf 3408183)) (node (node (lf 85231410240267290920763402) (lf 1116978477548355612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 1008908577555529786) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238713586335782) (lf 855785094202769428) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (node (lf 94569074278532) (lf 13422461000) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 101164197568520) (lf 14698504387) (lf 14698504387)) (node (lf 1007707) (lf 891820483057057824) (lf 1007707) (lf 1007707))) (node (node (lf 6346382602072256233604) (lf 981890277923356683) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 981879282807242796) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 936823494652723208) (lf 1728595) (lf 1728595)) (node (lf 3326231) (lf 7674728344649111994430) (lf 3326231) (lf 3326231))) (node (node (lf 46731190542357) (lf 9371846792941266337816) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 105558888153142) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 101164465258508) (lf 53332690034775) (lf 53332690034775)) (lf 3506497)) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 1008911876090396736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016103) (lf 101165136347158) (lf 16712016103) (lf 16712016103)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702001000833034) (lf 15435874388) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724082829) (lf 111058526748704) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783967) (lf 7305703377987562766374) (lf 17114783967) (lf 17114783967))) (node (node (lf 1187979) (lf 5772050443) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 900822184887795764) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120885333) (lf 7305703361494888349704) (lf 8120885333) (lf 8120885333)) (lf 3326241)) (node (node (lf 84023517438318590189256710) (lf 102265050841116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551866543) (lf 5772050486) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612319) (lf 1044936278015803404) (lf 140202699612319) (lf 140202699612319)) (lf 3244363)) (node (node (lf 990895282651873428) (lf 119858310889516) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486430125394151096454) (lf 9150503904843137646664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726385) (lf 7674728322658879438870) (lf 7315726385) (lf 7315726385)) (lf 3539325)))) (node (node (node (node (lf 548869) (lf 1008889888475185176) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 13690830902) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 1144026463994544204) (lf 57729259970569) (lf 57729259970569)) (node (lf 991349) (lf 7305676349792728727578) (lf 991349) (lf 991349))) (node (node (lf 7379382255801213173892) (lf 5637570571) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532859376786292748) (lf 981879282806980652) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 7453115184498247565320) (lf 14027448519) (lf 14027448519)) (node (lf 3383707) (lf 7674737340853250474026) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 10201235480) (lf 3288473609) (lf 3288473609)) (node (lf 12886417560) (lf 1035940071326974004) (lf 12886417560) (lf 12886417560)) (node (lf 12691900407449786056728) (lf 8560289124092278980616) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3178801)) (node (node (lf 84122774184073) (lf 85767544537116) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151800) (lf 8486367067296275890234) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 101165002129428) (lf 140752589652176) (lf 140752589652176)) (lf 3342681))) (node (node (node (lf 1335431) (lf 11543085067) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 136351925076026) (lf 11476967587) (lf 11476967587)) (node (lf 1044945627757707400) (lf 1144050653250650196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114783975) (lf 936838887815544864) (lf 17114783975) (lf 17114783975))) (node (node (lf 80999653353768227677749252) (lf 900822189115768890) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580074636) (lf 7527172396562072010796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 101553310987325458780586000) (lf 8191029983444245594120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293455) (lf 936856486981271620) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 837753099212242968) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221098) (lf 900822184887795766) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867210) (lf 6272568601973985820684) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440955)) (node (node (lf 120407194837147) (lf 9150422815860589019164) (lf 120407194837147) (lf 120407194837147)) (node (lf 42336097181763) (lf 9371927876426256826426) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805324288199) (lf 7305793440084505690132) (lf 135805324288199) (lf 135805324288199)) (lf 3424615))) (node (node (node (lf 2483200005) (lf 13691347020) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 126457259802696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 666609718919331852) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105565) (lf 936857579513495584) (lf 2105565) (lf 2105565))) (node (node (lf 7527046286980775231620) (lf 109956800512007) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564847) (lf 1144008871808499756) (lf 1564847) (lf 1564847)) (node (lf 14698569923) (lf 7305649318299359805448) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 8191291221909447508030) (lf 3277083) (lf 3277083))) (node (node (lf 83418980732527781374738436) (lf 1008889885857841176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356211759) (lf 1116998268757737526) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451415) (lf 7305649320498383061004) (lf 69825364451415) (lf 69825364451415)) (lf 3195205)) (node (node (lf 18143888187405) (lf 1008892084881113116) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 981890277923536960) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 7305649325995941199894) (lf 136355080093896) (lf 136355080093896)) (lf 3424633))) (node (node (node (lf 188423) (lf 94561490010123) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 15033172054) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 101166210834470) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249067257) (lf 909828290939273254) (lf 17249067257) (lf 17249067257))) (node (node (lf 1695889) (lf 123154362794070) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 981886979388424244) (lf 3691421747) (lf 3691421747)) (node (lf 6510272537) (lf 882806691161735176) (lf 6510272537) (lf 6510272537)) (lf 3309861)) (node (node (lf 711652314142883974) (lf 10469670940) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019871287689374) (lf 136347495596086) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9371954918371161129118) (lf 7305793435686459179020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3457357)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1035937872303784008) (lf 1646665) (lf 1646665)) (node (lf 202317388120112) (lf 8560181045397803286550) (lf 202317388120112) (lf 202317388120112)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 774704900767711243) (lf 286731) (lf 286731)) (node (lf 53330676293657) (lf 15033172022) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047028745) (lf 9150593979034708475980) (lf 7047028745) (lf 7047028745)) (node (lf 8523817079) (lf 7453277323980437848090) (lf 8523817079) (lf 8523817079))) (node (node (lf 1138699) (lf 139646432870411) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 900814488306368556) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 999900284157935664) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 126454038577176) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 123151745450036) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 6051198665889813790732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309873)) (node (node (lf 828746454143238280) (lf 1116978477548339228) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 918836584202731578) (lf 1597507) (lf 1597507)) (node (lf 1900708) (lf 999880487445200916) (lf 1900708) (lf 1900708)) (lf 3473755))) (node (node (node (lf 1597579) (lf 1138740) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 12885590080) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1117015860944044118) (lf 50033081294923) (lf 50033081294923)) (node (lf 141303956300009) (lf 891809487940616224) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 95117487743109) (lf 102260353220619) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 918828887621337132) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 7231817306008113594376) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227925) (lf 936857586492899398) (lf 3227925) (lf 3227925))) (node (node (lf 10403111059) (lf 864774696976515096) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 981886979388424246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 7674521151578461880332) (lf 15101305051) (lf 15101305051)) (lf 3244351)) (node (node (lf 120407194820755) (lf 9150449837458353291292) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953868501719538221060) (lf 9372062984415078187066) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15503777959) (lf 7674755343157132083220) (lf 15503777959) (lf 15503777959)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 704523) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 13690912844) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 675621316220600340) (lf 59928820162573) (lf 59928820162573)) (node (lf 2089087) (lf 7305676355290286866468) (lf 2089087) (lf 2089087))) (node (node (lf 90119) (lf 1117002667811340360) (lf 90119) (lf 90119)) (node (lf 35737416605713) (lf 9150566939844758159404) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308434414017740820) (lf 828753600028393480) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3440925) (lf 8191291225207982391364) (lf 3440925) (lf 3440925))) (node (node (lf 702645114753925252) (lf 1008889885857857560) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 69823216672815) (lf 1008916274136809526) (lf 69823216672815) (lf 69823216672815)) (node (lf 105784551419033653416149022) (lf 7010528436916257636364) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 86322065875085) (lf 9372062967922403770396) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 8265123235300205346880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892973) (lf 7305703369191469744150) (lf 892973) (lf 892973)) (lf 3187075))) (node (node (node (lf 1237127) (lf 918828887084204043) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 123159932829786) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 936845487368699952) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249018049) (lf 7305793449980110340134) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433735) (lf 1008926169741606923) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 105558888153140) (lf 12550824099) (lf 12550824099)) (node (lf 6510256201) (lf 7305766411889671651336) (lf 6510256201) (lf 6510256201)) (lf 3260711)) (node (node (lf 86871553228934) (lf 126454307012636) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 126450683002934) (lf 1581121) (lf 1581121)) (node (lf 6510338129) (lf 8191246158425383026700) (lf 6510338129) (lf 6510338129)) (lf 3244369)) (node (node (lf 6375612447) (lf 13422362676) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 1008916274136924232) (lf 40136939708425) (lf 40136939708425)) (node (lf 958547) (lf 882790193923620890) (lf 958547) (lf 958547)) (lf 1105931)))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 548899) (lf 548899)) (node (lf 87046201075363972919787536) (lf 105565599039546) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128107132035271) (lf 136347495612500) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523800679) (lf 7453340374375221149722) (lf 8523800679) (lf 8523800679))) (node (node (lf 614411) (lf 109960223064118) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 981879282806997036) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827023) (lf 5682272789415183171592) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 7305793455477668479024) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 837753097467379736) (lf 11879456905) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 123151745466420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 828743704692031500) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3473717)) (node (node (lf 101165338640520) (lf 85767544553500) (lf 101165338640520) (lf 101165338640520)) (node (lf 6644359235) (lf 1008908577555513402) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 7674593213570546450452) (lf 1892455) (lf 1892455)) (lf 3211615))) (node (node (node (lf 7158066364012550996100) (lf 12482723851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 126456722931776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893214411) (lf 9150593986731289870426) (lf 13893214411) (lf 13893214411)) (node (lf 140754200477880) (lf 127555697704992) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 95118293049477) (lf 918839882200645643) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 8486421102795223040044) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 792708304429383688) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211543) (lf 1044946176573243466) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 900803493995544600) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 1144016568389681206) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 7231817308207136849932) (lf 15101304989) (lf 15101304989)) (lf 3375425)) (node (node (lf 8043492070650799079562) (lf 8486403079600620503068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13758931139) (lf 9371846814931498893376) (lf 13758931139) (lf 13758931139)) (node (lf 7047274569) (lf 8560289130689348747284) (lf 7047274569) (lf 7047274569)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 15033171979) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 139651667968076) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 936830094608564244) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1720444884831944766) (lf 7305793448880598712356) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 385055) (lf 981896874993221643) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 112155286749236) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 7231889363602151653384) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 85772108734596) (lf 9150593950447406153752) (lf 85772108734596) (lf 85772108734596)) (node (lf 106115691405471) (lf 112155823800374) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862875) (lf 7305703363693911605260) (lf 140202833862875) (lf 140202833862875)) (lf 3293511)) (node (node (lf 103914386137229) (lf 109962706092076) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986883) (lf 9371981922920320254016) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892527) (lf 1044936278686892054) (lf 1892527) (lf 1892527)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 981879282806915083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926672416811) (lf 126458870415456) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 7305703380186586021930) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 85772107743256) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703188) (lf 109956800512052) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5704851481) (lf 7674728314962298044424) (lf 5704851481) (lf 5704851481)) (lf 3195179)) (node (node (lf 1677910037) (lf 7084324429206577840156) (lf 1677910037) (lf 1677910037)) (node (lf 175926222913568) (lf 1117015860944044086) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 7305586274501646270484) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424597)) (node (node (lf 4228112407) (lf 14630469684) (lf 4228112407) (lf 4228112407)) (node (lf 7047028807) (lf 9150566955237920948296) (lf 7047028807) (lf 7047028807)) (node (lf 1007667) (lf 7305649328194964455450) (lf 1007667) (lf 1007667)) (lf 10201653272))))) (node (node (node (node (node (lf 90117) (lf 900803497418096664) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 12482723894) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 981896874993287244) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 6494019610548032061466) (lf 2023603) (lf 2023603))) (node (node (lf 84122371432581) (lf 105557411659787) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 139654620758136) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 6272523563778688778248) (lf 6375989323) (lf 6375989323)) (node (lf 3350935) (lf 7453340383171314171946) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 105563317338136) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 112155823800372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120770585) (lf 8560181037701221892104) (lf 8120770585) (lf 8120770585)) (lf 3457325)) (node (node (lf 2214797333) (lf 9150359765465805717532) (lf 2214797333) (lf 2214797333)) (node (lf 141300197695665) (lf 864793388674187322) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668572) (lf 7305604288900155785236) (lf 140752589668572) (lf 140752589668572)) (lf 3211609))) (node (node (node (lf 1335429) (lf 1116978477548142599) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 1144034160575987796) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986667575) (lf 7674755346455666966554) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 123151745204235) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 7527136367765052981292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448841) (lf 7231799291609604079624) (lf 5436448841) (lf 5436448841)) (node (lf 3211535) (lf 936853188446388286) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 1116976278525100056) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 1144034160575987764) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 7674512144379207122956) (lf 122610245066907) (lf 122610245066907)) (lf 3424567)) (node (node (lf 85232590831888008332066826) (lf 1144000075715231772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 1116994970223034426) (lf 14161600707) (lf 14161600707)) (node (lf 16577798375) (lf 891813891221798932) (lf 16577798375) (lf 16577798375)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 13422911560) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 13422477384) (lf 56628540137507) (lf 56628540137507)) (node (lf 8043708269824413548682) (lf 891787500862357512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007675) (lf 936856480001851424) (lf 1007675) (lf 1007675))) (node (node (lf 7526974222789667537028) (lf 1008911876090232843) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1008900880974118956) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 6272631650169745866760) (lf 5839167571) (lf 5839167571)) (node (lf 3162395) (lf 7674737351848366751806) (lf 3162395) (lf 3162395))) (node (node (lf 46732801155093) (lf 918817892505059352) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244535) (lf 981890277923356726) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 882782497342226444) (lf 69825498701915) (lf 69825498701915)) (lf 3522881)) (node (node (lf 18143888236565) (lf 85767679016988) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 1035933474257272896) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 855766396733489174) (lf 15638257865) (lf 15638257865)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 16643981323) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520702000933650442) (lf 16643981396) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 792723702625468452) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783935) (lf 855785095410728998) (lf 17114783935) (lf 17114783935))) (node (node (lf 1187975) (lf 119852807913483) (lf 1187975) (lf 1187975)) (node (lf 105564995960976) (lf 918836583665713204) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167513) (lf 7453277314084833198088) (lf 5839167513) (lf 5839167513)) (lf 3178789)) (node (node (lf 84023517546408279848181766) (lf 105563585773596) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200551866527) (lf 119852807913526) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621479630) (lf 7305766414088694906892) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342667)) (node (node (lf 990895282651873420) (lf 123156845821996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035937878814244998) (lf 109956934828104) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315529777) (lf 7453376400973216923670) (lf 7315529777) (lf 7315529777)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 1116976279532273688) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 688182) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047094345) (lf 1035940071327055948) (lf 7047094345) (lf 7047094345)) (node (lf 958549) (lf 7674611231267590848538) (lf 958549) (lf 958549))) (node (node (lf 900799099506311300) (lf 5771788299) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 1035922479140732972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 5534689829625983565832) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 855785096081817648) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 10201251864) (lf 5435957257) (lf 5435957257)) (node (lf 16644571321) (lf 1117004865827602484) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449651839000) (lf 5534689831825006821388) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3211569)) (node (node (lf 101715094462613) (lf 85767678754844) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151792) (lf 9150449853951027707962) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913024067) (lf 882786895388737556) (lf 6913024067) (lf 6913024067)) (lf 3359067))) (node (node (node (lf 1597575) (lf 425991) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249747592) (lf 1008926169741606998) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654621749478) (lf 101166210138144) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 81000833945388945089052676) (lf 900822184887795723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 900814489111822380) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 8559964864919107715080) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326223) (lf 999906881764573252) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 837753099346460696) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221082) (lf 918836583665713206) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867162) (lf 7231799293808627335180) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473723)) (node (node (lf 102814874558611) (lf 9371783744745506291740) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 9150593969139103825978) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 7453367392674450538516) (lf 128108608413863) (lf 128108608413863)) (lf 3457383))) (node (node (node (lf 4630683653) (lf 1106004) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 136352864600136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 101164466003980) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105533) (lf 1044943972181000224) (lf 2105533) (lf 2105533))) (node (node (lf 139275) (lf 109960223178824) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 1035922479141011500) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7453223270889304653832) (lf 14698569875) (lf 14698569875)) (node (lf 3326235) (lf 7674737355146901635140) (lf 3326235) (lf 3326235))) (node (node (lf 86321931657363) (lf 1116976278525345816) (lf 86321931657363) (lf 86321931657363)) (node (lf 69823350956087) (lf 918844280247222326) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451407) (lf 6272640659568023879692) (lf 69825364451407) (lf 69825364451407)) (lf 3227973)) (node (node (lf 1279039888305635340) (lf 1035913683047989276) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687883331) (lf 1008911876090413120) (lf 56630687883331) (lf 56630687883331)) (node (lf 1663147) (lf 828753600967917590) (lf 1663147) (lf 1663147)) (lf 3449251))) (node (node (node (lf 319495) (lf 94561624227851) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 15435874390) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 101166881873968) (lf 121510062301325) (lf 121510062301325)) (node (lf 17249067233) (lf 936849888703545382) (lf 17249067233) (lf 17249067233))) (node (node (lf 1433739) (lf 136348502523990) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 1116994970222805044) (lf 3959857203) (lf 3959857203)) (node (lf 8120885321) (lf 891813890416492552) (lf 8120885321) (lf 8120885321)) (lf 3162407)) (node (node (lf 711652314142883974) (lf 10469687324) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9371810785588751483038) (lf 139646433132598) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1144037465621381278) (lf 7674728317161321299980) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490125)) (node (node (lf 2214846491) (lf 442420) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 1117002666804412488) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317387923504) (lf 765696601867157530) (lf 202317387923504) (lf 202317387923504)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 85765396856843) (lf 548875) (lf 548875)) (node (lf 87045020344130017658339344) (lf 15435874358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614661) (lf 9372062994310682837068) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121147495) (lf 855785094605422618) (lf 8121147495) (lf 8121147495))) (node (node (lf 106507) (lf 102258474139659) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 918828887084285996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 7231790284410349322248) (lf 1695947) (lf 1695947)) (node (lf 3293449) (lf 1044936280431722544) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 136349643374616) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 126450682986548) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 6124985642184786214924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3375413)) (node (node (lf 84122707067016) (lf 837755296490635292) (lf 84122707067016) (lf 84122707067016)) (node (lf 4765294659) (lf 9150503897146556252218) (lf 4765294659) (lf 4765294659)) (node (lf 15570862244) (lf 7674584206371291693076) (lf 15570862244) (lf 15570862244)) (lf 3490139))) (node (node (node (lf 1335443) (lf 1105974) (lf 1335443) (lf 1335443)) (node (lf 801734203301724323) (lf 12885606464) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 99739700883462732043010058) (lf 1144037459110920278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905775456441) (lf 936845484885409824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95118293082253) (lf 981886979388424203) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 918828887755554860) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 7305604282303086018568) (lf 123709085524113) (lf 123709085524113)) (node (lf 3277077) (lf 999907981276201030) (lf 3277077) (lf 3277077))) (node (node (lf 12013723795) (lf 864774697110732824) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 1008908577555300406) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 6125012663782550487052) (lf 14832853197) (lf 14832853197)) (lf 3277119)) (node (node (lf 120409073901723) (lf 9371810766343270563868) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953868503918762827780) (lf 7527172407557188288576) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1108013067185733798) (lf 8560199058696801173524) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 14630838362) (lf 11074084997) (lf 11074084997)) (node (lf 126455045701766) (lf 119860458373196) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124497688531386436) (lf 101165002874900) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1720444884832141406) (lf 7305703376888051138596) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 253963) (lf 1144024265575612488) (lf 253963) (lf 253963)) (node (lf 4362477613) (lf 9150593961442522431532) (lf 4362477613) (lf 4362477613)) (node (lf 6376054855) (lf 7231871349203642138632) (lf 6376054855) (lf 6376054855)) (node (lf 3473693) (lf 8560226106682844512324) (lf 3473693) (lf 3473693))) (node (node (lf 85772108734610) (lf 1116976278525362200) (lf 85772108734610) (lf 85772108734610)) (node (lf 96111964126363120197550110) (lf 1035937872303685686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424664121374) (lf 7305676342096147333132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211591)) (node (node (lf 103914386186389) (lf 11543150636) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 9150566950839874437184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 7674638250666331865110) (lf 7315497005) (lf 7315497005)) (lf 3219847))) (node (node (node (lf 1368199) (lf 94563637493771) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 936845487771353136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17248821441) (lf 7674728331454972461094) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695879) (lf 1144034160575987723) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 981890277923356724) (lf 12550824083) (lf 12550824083)) (node (lf 8120967253) (lf 7674701293364533772296) (lf 8120967253) (lf 8120967253)) (lf 3309863)) (node (node (lf 1253401) (lf 136349911810076) (lf 1253401) (lf 1253401)) (node (lf 35738356162593) (lf 136347495612470) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338081) (lf 8191264172823892541452) (lf 6510338081) (lf 6510338081)) (lf 3260753)) (node (node (lf 2080595991) (lf 13690830900) (lf 2080595991) (lf 2080595991)) (node (lf 5436416071) (lf 1117002666804428872) (lf 5436416071) (lf 5436416071)) (node (lf 1007735) (lf 891797393312579610) (lf 1007735) (lf 1007735)) (lf 94567060045835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767544340491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972785569808) (lf 109963645616186) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 114912455614601) (lf 139646433149012) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523800663) (lf 7674701303260138422298) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155211) (lf 5637586955) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 1116987273641377836) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 675614713043927048) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 7674728336952530599984) (lf 3244301) (lf 3244301))) (node (node (lf 14026940553) (lf 864774695634255896) (lf 14026940553) (lf 14026940553)) (node (lf 105016045559979) (lf 126450683002932) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350227) (lf 7010429357724455305228) (lf 122610379350227) (lf 122610379350227)) (lf 3506485)) (node (node (lf 101165338624136) (lf 85767678771228) (lf 101165338624136) (lf 101165338624136)) (node (lf 13356277955) (lf 1116994970223018042) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7674611227969055965204) (lf 57731273252903) (lf 57731273252903)) (lf 3244383))) (node (node (node (lf 872488965) (lf 12886007872) (lf 872488965) (lf 872488965)) (node (lf 1315075282931302404) (lf 136352327729216) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 13758980291) (lf 9372063002007264231514) (lf 13758980291) (lf 13758980291)) (node (lf 136905708339384) (lf 891817184522125344) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 112710479093893) (lf 105558753935371) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 9150503889449974857772) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 101164196823048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227927) (lf 1044949475108126800) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 900803494129762328) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 900825483422728246) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 7305604284502109274124) (lf 14832738461) (lf 14832738461)) (lf 3408193)) (node (node (lf 8043618172539944263818) (lf 918820091528314908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13758963909) (lf 918839882737614912) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755017) (lf 693636808134836246) (lf 66527500755017) (lf 66527500755017)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 15033524320) (lf 13221601413) (lf 13221601413)) (node (lf 25841543503907) (lf 704596) (lf 25841543503907) (lf 25841543503907)) (node (lf 12249124497688531337228) (lf 909809595953266710) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17249067231) (lf 7674737337554715590692) (lf 17249067231) (lf 17249067231))) (node (node (lf 647199) (lf 1008918473160097803) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 5771804724) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038389123694614) (lf 828759097586614280) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3211553)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 981896874993221686) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195679) (lf 7674638245168773726220) (lf 123710025195679) (lf 123710025195679)) (lf 3342663)) (node (node (lf 121506572181645) (lf 112161729380396) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007083520195) (lf 9372062987713613070400) (lf 127007083520195) (lf 127007083520195)) (node (lf 2089167) (lf 7305766419586253045782) (lf 2089167) (lf 2089167)) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 1008900880973791243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 136354475212896) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 5534653800828964536328) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 855785095679164458) (lf 3252619) (lf 3252619))) (node (node (lf 7600842271574581133446) (lf 702645110390882328) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11363716796102272647188) (lf 109956934729780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120868889) (lf 8191237149027105013768) (lf 8120868889) (lf 8120868889)) (lf 3244331)) (node (node (lf 18143619768329) (lf 7379472334386467536924) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691421881) (lf 1144037459110920246) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212113) (lf 7674521155976508391444) (lf 123710025212113) (lf 123710025212113)) (lf 3490133)) (node (node (lf 6375596055) (lf 15033172020) (lf 6375596055) (lf 6375596055)) (node (lf 4899528713) (lf 9371927884122838220872) (lf 4899528713) (lf 4899528713)) (node (lf 811059) (lf 7453223280784909303834) (lf 811059) (lf 811059)) (lf 774702707851493400))))) (node (node (node (node (node (lf 155653) (lf 83571944095768) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 12885426230) (lf 12819095703) (lf 12819095703)) (node (lf 7047028805) (lf 1035940071327039564) (lf 7047028805) (lf 7047028805)) (node (lf 1728691) (lf 7010528444612839030810) (lf 1728691) (lf 1728691))) (node (node (lf 110511187435657) (lf 109955995041803) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 900814488306352172) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 6493884492663606050824) (lf 6375989319) (lf 6375989319)) (node (lf 3449251) (lf 8191210146121038413866) (lf 3449251) (lf 3449251))) (node (node (lf 5435957261) (lf 109961363914776) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 981896874993221684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792315561036808216) (lf 8191291192222633558024) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3506477)) (node (node (lf 1677893641) (lf 85765531271196) (lf 1677893641) (lf 1677893641)) (node (lf 869299194305118384) (lf 864793388808405050) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 7674539170375017906196) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227993))) (node (node (node (lf 1597573) (lf 1144000075715018763) (lf 1597573) (lf 1597573)) (node (lf 3422904355) (lf 123157785346106) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035209) (lf 1117015860944044116) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114800375) (lf 8191264180520473935898) (lf 17114800375) (lf 17114800375))) (node (node (lf 42334217707533) (lf 139646432886795) (lf 42334217707533) (lf 42334217707533)) (node (lf 846773498580123788) (lf 864785692092792876) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6510223437) (lf 7305586267904576503816) (lf 6510223437) (lf 6510223437)) (node (lf 3244303) (lf 999903583229689918) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 1143997876691976216) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 1144050653250650164) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (lf 3359035)) (node (node (lf 85232590957989897410068490) (lf 7084387479601361141788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 1144016568389910586) (lf 14161633475) (lf 14161633475)) (node (lf 15638257863) (lf 1044936278552674324) (lf 15638257863) (lf 15638257863)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 13691314252) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 119860189937736) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 999873891919446024) (lf 1679437) (lf 1679437)) (node (lf 1007725) (lf 999906875724562464) (lf 1007725) (lf 1007725))) (node (node (lf 7527046280383705464964) (lf 1144019866924613643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433771) (lf 1035922479140995116) (lf 1433771) (lf 1433771)) (node (lf 6107603027) (lf 6493992579054663139336) (lf 6107603027) (lf 6107603027)) (node (lf 3195163) (lf 8191246185913173721150) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 83568655761432) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244527) (lf 1008911876090232886) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701911) (lf 891789696731185164) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 18143888236557) (lf 1008892084881096732) (lf 18143888236557) (lf 18143888236557)) (node (lf 43435608825923) (lf 1116998268757901376) (lf 43435608825923) (lf 43435608825923)) (node (lf 136904835915977) (lf 891795194289324054) (lf 136904835915977) (lf 136904835915977)) (lf 3375481))) (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 17046683732) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 101166076616740) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114587327) (lf 882806693175001126) (lf 17114587327) (lf 17114587327))) (node (node (lf 1302673) (lf 123154362794068) (lf 1302673) (lf 1302673)) (node (lf 105564995944592) (lf 102260219002932) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510272585) (lf 8191147077034557440008) (lf 6510272585) (lf 6510272585)) (lf 3195173)) (node (node (lf 84023517546408279781031942) (lf 109961632350236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144299262110) (lf 123151745450038) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708908190) (lf 7453340366678639755276) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375437)) (node (node (lf 8117414155484147122316) (lf 126455380754476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177416278150) (lf 981894675970031688) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047094321) (lf 7674737329858134196246) (lf 7047094321) (lf 7047094321)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 10469212171) (lf 548871) (lf 548871)) (node (lf 53328528777241) (lf 704566) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416009) (lf 1117004865827684428) (lf 5436416009) (lf 5436416009)) (node (lf 958517) (lf 8191120065332397817882) (lf 958517) (lf 958517))) (node (node (lf 900803497552822404) (lf 119852807651339) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532859376786243596) (lf 1116987273641361452) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712335) (lf 5682263782215928414216) (lf 1712335) (lf 1712335)) (node (lf 3211529) (lf 882806693846089776) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 119856968712216) (lf 3288604689) (lf 3288604689)) (node (lf 16644513944) (lf 5772050484) (lf 16644513944) (lf 16644513944)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 101715094462601) (lf 981870486713958428) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231119024) (lf 8043681238323460374586) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15637979301) (lf 891794094777696276) (lf 15637979301) (lf 15637979301)) (lf 3391835))) (node (node (node (lf 1204363) (lf 1105972) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249731208) (lf 1035947767908483158) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2039929) (lf 891803990382395424) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017446539126980612) (lf 918836583665713163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 900814489246040108) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 693629111553441800) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178773) (lf 1044942878038360132) (lf 3178773) (lf 3178773))) (node (node (lf 12013707411) (lf 9371783742546483036184) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844155546) (lf 102260219002934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 7305586270103599759372) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506491)) (node (node (lf 120407060603027) (lf 7379562406379015110684) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 9371954898024021098554) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 7674728321559367811092) (lf 16577781959) (lf 16577781959)) (lf 3178857))) (node (node (node (lf 4630814725) (lf 688139) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 139651399532616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710733) (lf 936825696159399948) (lf 59928551710733) (lf 59928551710733)) (node (lf 1810621) (lf 936859778536783904) (lf 1810621) (lf 1810621))) (node (node (lf 385041) (lf 981894675969933323) (lf 385041) (lf 385041)) (node (lf 35737416622125) (lf 1116987273641639980) (lf 35737416622125) (lf 35737416622125)) (node (lf 119860928987282) (lf 6272640657369000624136) (lf 119860928987282) (lf 119860928987282)) (node (lf 3375389) (lf 8191246189211708604484) (lf 3375389) (lf 3375389))) (node (node (lf 86321931657349) (lf 1143997876692221976) (lf 86321931657349) (lf 86321931657349)) (node (lf 69823350956079) (lf 109956800512054) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364418639) (lf 828753600296828940) (lf 69825364418639) (lf 69825364418639)) (lf 3260741)) (node (node (lf 1279038238836817932) (lf 1116978477548617756) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687948871) (lf 1116998268757917760) (lf 56630687948871) (lf 56630687948871)) (node (lf 1654954) (lf 7305658333195195957270) (lf 1654954) (lf 1654954)) (lf 3473785))) (node (node (node (lf 581639) (lf 837764092583575563) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 16643981398) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 101166881923120) (lf 121509793800333) (lf 121509793800333)) (node (lf 17249067201) (lf 999900283486847014) (lf 17249067201) (lf 17249067201))) (node (node (lf 1695883) (lf 139647037456470) (lf 1695883) (lf 1695883)) (node (lf 3557187603) (lf 1144016568389681204) (lf 3557187603) (lf 3557187603)) (node (lf 5839069209) (lf 936849886690279432) (lf 5839069209) (lf 5839069209)) (lf 3211559)) (node (node (lf 83573018345606) (lf 119857237147676) (lf 83573018345606) (lf 83573018345606)) (node (lf 1144019871287591070) (lf 119852807929910) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144036915530023070) (lf 7453376395475658784780) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178833)) (node (node (lf 2214846487) (lf 12482723892) (lf 2214846487) (lf 2214846487)) (node (lf 4899528773) (lf 1144024264971288648) (lf 4899528773) (lf 4899528773)) (node (lf 202317119488048) (lf 101165404782618) (lf 202317119488048) (lf 202317119488048)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 85765531074571) (lf 286739) (lf 286739)) (node (lf 87046200935750735069642768) (lf 16643981366) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128106595147973) (lf 119852807929940) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121147479) (lf 999900282681540634) (lf 8121147479) (lf 8121147479))) (node (node (lf 221195) (lf 105557411676171) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 94563637575724) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 7305577260705321746440) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 7305766433879904206896) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 139648178307096) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 136347495596084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 6272559594774731063308) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3391797)) (node (node (lf 101165338640532) (lf 864776894657511452) (lf 101165338640532) (lf 101165338640532)) (node (lf 5033730115) (lf 102260353433658) (lf 5033730115) (lf 5033730115)) (node (lf 1605796) (lf 828753600833699860) (lf 1605796) (lf 1605796)) (lf 3539291))) (node (node (node (lf 1597587) (lf 442379) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 119859653066816) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 1144040757645852758) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141303956185273) (lf 108863999754272) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112710479126669) (lf 1144016568389681163) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 8043699245025388494892) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 7453178234893030866952) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326229) (lf 1044943977549987910) (lf 3326229) (lf 3326229))) (node (node (lf 14161207443) (lf 9150449835259330035736) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 1035930175722176566) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 6272586616372495335436) (lf 14832853149) (lf 14832853149)) (lf 3309887)) (node (node (lf 120409073868947) (lf 7527172387765978988572) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 900825484228100160) (lf 112713432342723) (lf 112713432342723)) (node (lf 1908841) (lf 8191291198819703324692) (lf 1908841) (lf 1908841)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 14630469643) (lf 13221568645) (lf 13221568645)) (node (lf 126455515504774) (lf 123158993305676) (lf 126455515504774) (lf 126455515504774)) (node (lf 100344827885064449117683724) (lf 909808496441638932) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1720444884832141374) (lf 855785095276511268) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 385035) (lf 112155823800331) (lf 385035) (lf 385035)) (node (lf 4362477585) (lf 9372062976718496792620) (lf 4362477585) (lf 4362477585)) (node (lf 6376054807) (lf 7305658325498614562824) (lf 6376054807) (lf 6376054807)) (node (lf 3490077) (lf 8191291226307494019142) (lf 3490077) (lf 3490077))) (node (node (lf 83572884127876) (lf 1143997876692238360) (lf 83572884127876) (lf 83572884127876)) (node (lf 96114251527134608588390430) (lf 1117002666804314166) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424395685918) (lf 7453250294686092181516) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227975)) (node (node (lf 103914386186381) (lf 11543167020) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848774) (lf 9150593972437638709312) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2089191) (lf 891813891356016662) (lf 2089191) (lf 2089191)) (lf 3375485))) (node (node (node (lf 1630343) (lf 94567060389932) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 136354072559706) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 114361558327376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1157564758855778496) (lf 7674737338654227218470) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1433759) (lf 1117015860944044039) (lf 1433759) (lf 1433759)) (node (lf 102266595197074) (lf 1116998268757737524) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510256153) (lf 7305793433487435923464) (lf 6510256153) (lf 6510256153)) (lf 3326247)) (node (node (lf 18143619768341) (lf 139648446742556) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028272) (lf 139646433148982) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 675621310113693716) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 4228112411) (lf 688180) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 1144024264971305032) (lf 57729796874311) (lf 57729796874311)) (node (lf 974899) (lf 909811792090497050) (lf 974899) (lf 974899)) (lf 105562176487435)))) (node (node (node (node (lf 1106053) (lf 85767678558219) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 112162668904506) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 1008926169741606996) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523800631) (lf 7305793443383040573466) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 9060401206) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 7527109346167288709164) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 6051207670890045292552) (lf 5436465229) (lf 5436465229)) (node (lf 3260685) (lf 7674737344151785357360) (lf 3260685) (lf 3260685))) (node (node (lf 14027202705) (lf 83568521297944) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 136347495612468) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 7231790286609372577804) (lf 122610379350219) (lf 122610379350219)) (lf 3522869)) (node (node (lf 1269787) (lf 981870486713974812) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1144016568389894202) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 7305703368091958116372) (lf 56631493189671) (lf 56631493189671)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 12885426187) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 139650862661696) (lf 11611185315) (lf 11611185315)) (node (lf 14698520779) (lf 9372063005305799114848) (lf 14698520779) (lf 14698520779)) (node (lf 140754200363192) (lf 936853181466918944) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 112711552835717) (lf 105562176667712) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 9371864818334892130348) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 882780298318970888) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3277079) (lf 1044957171689521246) (lf 3277079) (lf 3277079))) (node (node (lf 29139004465171) (lf 8265042148516679974936) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 918839882200645686) (lf 12684992669) (lf 12684992669)) (node (lf 1008927827197264028) (lf 7453178237092054122508) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3440961)) (node (node (lf 8043618171440365453450) (lf 918820091662532636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490495621) (lf 9150503900445091135552) (lf 13490495621) (lf 13490495621)) (node (lf 8121032777) (lf 7010456384819777716246) (lf 8121032777) (lf 8121032777)) (lf 3506545))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 14630469716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 765696606900404250) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249067199) (lf 828755801064947750) (lf 17249067199) (lf 17249067199))) (node (node (lf 647215) (lf 1144026463994478603) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 136347495350324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510272597) (lf 7010555456314998652936) (lf 6510272597) (lf 6510272597)) (lf 3244321)) (node (node (lf 47832447000599) (lf 10469408796) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117039) (lf 1008918473160097846) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 855785093665898508) (lf 140202833862863) (lf 140202833862863)) (lf 3162443)) (node (node (lf 846763051944411276) (lf 11543412780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127007486189767) (lf 918844280784126024) (lf 127007486189767) (lf 127007486189767)) (node (lf 2089135) (lf 8191210135125922136086) (lf 2089135) (lf 2089135)) (lf 3473789))) (node (node (node (lf 9740205138888510980100) (lf 1144008871808172043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 139653010145376) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 5682227753418909384712) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 891813892698193962) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 702645110525100056) (lf 1187857) (lf 1187857)) (node (lf 1387172460461588500) (lf 981894675969933364) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120967241) (lf 8560172030501967134728) (lf 8120967241) (lf 8120967241)) (lf 3309867)) (node (node (lf 2214797335) (lf 7527046286976412385308) (lf 2214797335) (lf 2214797335)) (node (lf 106115691389105) (lf 1144040757645852726) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 6272586620770541846548) (lf 141302345490641) (lf 141302345490641)) (lf 3539285)) (node (node (lf 6375858207) (lf 15435874356) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 9150593976835685220424) (lf 57729259986953) (lf 57729259986953)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987)) (lf 774702701744422923))))) (node (node (node (node (node (lf 286725) (lf 83571944112152) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 13422362678) (lf 14966579351) (lf 14966579351)) (node (lf 4899512329) (lf 1117004865827668044) (lf 4899512329) (lf 4899512329)) (node (lf 16510501042) (lf 7231889373497756303386) (lf 16510501042) (lf 16510501042))) (node (node (lf 684626317392527492) (lf 112155286732811) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786292772) (lf 94563637559340) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 7305541231908302716936) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 7305793452179133595690) (lf 3482023) (lf 3482023))) (node (node (lf 2214731785) (lf 112160387203096) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184537) (lf 1008918473160097844) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900401952093700120) (lf 8560226073697495678984) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3522861)) (node (node (lf 2214797321) (lf 918820090991247388) (lf 2214797321) (lf 2214797321)) (node (lf 9445602264933595545776) (lf 8265006138411358617658) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668560) (lf 8559982885914686996500) (lf 140752589668560) (lf 140752589668560)) (lf 3277145))) (node (node (node (lf 1204359) (lf 11543830572) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 936859236700815496) (lf 1144040757645852756) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712130791) (lf 891802890870751264) (lf 16712130791) (lf 16712130791))) (node (node (lf 42334217805837) (lf 864793387331960843) (lf 42334217805837) (lf 42334217805837)) (node (lf 846771849111306380) (lf 8043645201829859950636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 7674521149379438624776) (lf 6510223433) (lf 6510223433)) (node (lf 3260687) (lf 891820490707484740) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 7084387477402337886232) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 864793387331960886) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 8559955859918876213260) (lf 120410684874907) (lf 120410684874907)) (lf 3391803)) (node (node (lf 102815008792731) (lf 8043618171436002656284) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 7305766418486741418004) (lf 15638257831) (lf 15638257831)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 123158724870216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 666609718516678668) (lf 44535388921925) (lf 44535388921925)) (node (lf 208915397509228) (lf 909835981346619424) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 7527046286980976582794) (lf 918844280247222279) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433767) (lf 1116987273641623596) (lf 1433767) (lf 1433767)) (node (lf 6107619411) (lf 7231862342004387381256) (lf 6107619411) (lf 6107619411)) (node (lf 3244315) (lf 8560181067388035842110) (lf 3244315) (lf 3244315))) (node (node (lf 83417800140907063963435012) (lf 981868287690965016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823350956091) (lf 1035933474257109046) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 936825693675978764) (lf 52232909938767) (lf 52232909938767)) (lf 3178821)) (node (node (lf 15944730714125) (lf 1116978477548601372) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 1144019866924777536) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016073) (lf 936831191234117654) (lf 16712016073) (lf 16712016073)) (lf 3408249))) (node (node (node (lf 73735) (lf 17046683659) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 14630469718) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 101166210785318) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153061708849987774) (lf 891813892429758502) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1433745) (lf 139646433132555) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 102260353220660) (lf 1466419) (lf 1466419)) (node (lf 8120967255) (lf 855785093397463048) (lf 8120967255) (lf 8120967255)) (lf 3227941)) (node (node (lf 87421443301523) (lf 112160655638556) (lf 87421443301523) (lf 87421443301523)) (node (lf 1144019871287689390) (lf 126450682986550) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144037465621479582) (lf 7674701295563557027852) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391821)) (node (node (lf 990895282651824268) (lf 136350985551916) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035941177349128326) (lf 1008916274136907848) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317388120144) (lf 8191246163922941165590) (lf 202317388120144) (lf 202317388120144)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 10470121500) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 14630469686) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874249) (lf 9150566957436944203852) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023543) (lf 7305703371390492999706) (lf 2023543) (lf 2023543))) (node (node (lf 900803498022609030) (lf 126453166161972) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292645) (lf 837764092583657516) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 666607513789169672) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 891813893100847152) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 123155503644696) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 119852807913524) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 666609712812425228) (lf 52232909840411) (lf 52232909840411)) (lf 3260721)) (node (node (lf 101715094446217) (lf 1035913683047710748) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620096901296) (lf 9371846811632964010042) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1900740) (lf 936830091722489876) (lf 1900740) (lf 1900740)) (lf 3440987))) (node (node (node (lf 1335435) (lf 425995) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 112163071557696) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1117012562409111638) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583272) (lf 936839987327189024) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000834017453136398098442) (lf 102260219002891) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 8043681230626878980140) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 6493947543058389352456) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195157) (lf 909835988728627270) (lf 3195157) (lf 3195157))) (node (node (lf 14161191059) (lf 7379562404179991855128) (lf 14161191059) (lf 14161191059)) (node (lf 846779546229620890) (lf 102260353220662) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 990912328639266970) (lf 7453160222693544607756) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522875)) (node (node (lf 120409073885339) (lf 864776896133988380) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953832472922519257092) (lf 9371981919621785370682) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 7674737328758622568468) (lf 16577781927) (lf 16577781927)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 1106006) (lf 9463472261) (lf 9463472261)) (node (lf 95668720124038) (lf 13690896460) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 936825696562053132) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181671612) (lf 828753601907441700) (lf 17181671612) (lf 17181671612))) (node (node (lf 647185) (lf 1008916276754251848) (lf 647185) (lf 647185)) (node (lf 4362477615) (lf 8486484153190006341676) (lf 4362477615) (lf 4362477615)) (node (lf 5704818709) (lf 6494001586253917896712) (lf 5704818709) (lf 5704818709)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773))) (node (node (lf 702645114753925252) (lf 981868287690981400) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 69823216705591) (lf 981894675969933366) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664186958) (lf 7674593209172499939340) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3342661)) (node (node (lf 1279039888305586188) (lf 9150593952646429409308) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98530627489893313900199942) (lf 1144019866924793920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893005) (lf 828759098526138390) (lf 893005) (lf 893005)) (lf 3539321))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 1122439) (lf 1122439)) (node (lf 12550758563) (lf 17046683734) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769924) (lf 882802292242808880) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17249018081) (lf 1044936279760633894) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302663) (lf 139646433148939) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 900825483422728244) (lf 3959873587) (lf 3959873587)) (node (lf 8120885273) (lf 7231979435594699227144) (lf 8120885273) (lf 8120885273)) (lf 3227943)) (node (node (lf 86871620378758) (lf 123155772080156) (lf 86871620378758) (lf 86871620378758)) (node (lf 1144019321196232862) (lf 123151745466422) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843297) (lf 7674737324360576057356) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 4228128799) (lf 12885426228) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 981894675970048072) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657384043480219696) (lf 855768595756744730) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 837755296490422283) (lf 548883) (lf 548883)) (node (lf 87046201075363972919820304) (lf 17046683702) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 110514274869385) (lf 123151745466452) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147447) (lf 1044936278955327514) (lf 8121147447) (lf 8121147447))) (node (node (lf 352267) (lf 105562444922934) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 94563771793452) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695943) (lf 7674512142180183867400) (lf 1695943) (lf 1695943)) (node (lf 3178765) (lf 7453340386469849055280) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 8486276976612030644248) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957843482) (lf 119852807929908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 6493920523659648335884) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424565)) (node (node (lf 828746454143238280) (lf 918820090991263772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5033746499) (lf 981886979388637242) (lf 5033746499) (lf 5033746499)) (node (lf 15570862244) (lf 7305658332095684329492) (lf 15570862244) (lf 15570862244)) (lf 3162463))) (node (node (node (lf 1597603) (lf 1138742) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 123158187999296) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175256455500754599946) (lf 1144050653250650198) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140754200477928) (lf 122058139484192) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 112711552868493) (lf 900825483422728203) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 8265060173910305767468) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 738665108095631368) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162391) (lf 999910180299456586) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 9371810764144247308312) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 1116994970222805046) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 828747003226963980) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 900805693018800156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13490495683) (lf 900825484362317888) (lf 13490495683) (lf 13490495683)) (node (lf 8121032807) (lf 8560226080294565445652) (lf 8121032807) (lf 8121032807)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 136353133035596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 936830094205911060) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 14093884496544902398014) (lf 1044936279626416164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 385031) (lf 112155958018059) (lf 385031) (lf 385031)) (node (lf 11215908654132681342992) (lf 102258474139700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839052823) (lf 6494019600652427411464) (lf 5839052823) (lf 5839052823)) (node (lf 3522845) (lf 8560226107782356140102) (lf 3522845) (lf 3522845))) (node (node (lf 85771907383428) (lf 8265123213309972791320) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405487) (lf 1144024264971190326) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658223678075989245982) (lf 8191120057635816423436) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260743)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 9371954901322555981888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892559) (lf 999900282413105174) (lf 1892559) (lf 1892559)) (lf 3391869))) (node (node (node (lf 1122313) (lf 94563771711499) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 139652607492186) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 999913474338046032) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3187075) (lf 8560181054193896308774) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 1144037459110920203) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703204) (lf 918844280247222324) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120868937) (lf 7453367386077380771848) (lf 8120868937) (lf 8120868937)) (lf 3162411)) (node (node (lf 13745439023113) (lf 774704901438930972) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028256) (lf 1035951066443415606) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510223393) (lf 828744804740546580) (lf 6510223393) (lf 6510223393)) (lf 3391829)) (node (node (lf 6375596059) (lf 704564) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 8265123239698251857992) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007699) (lf 936833390257373210) (lf 1007699) (lf 1007699)) (lf 702645113813434392)))) (node (node (node (node (lf 1138821) (lf 981870486713761803) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 12482936890) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035269) (lf 1035947767908483156) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798679) (lf 7453376403172240179226) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400971) (lf 5771804683) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 837764094462738476) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 6493929528659879837704) (lf 5436465225) (lf 5436465225)) (node (lf 3326221) (lf 882809992917844030) (lf 3326221) (lf 3326221))) (node (node (lf 936845489248239752) (lf 83568655515672) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916399583387) (lf 1035947767908483124) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 7305577262904345001996) (lf 122610379350171) (lf 122610379350171)) (lf 3359031)) (node (node (lf 50031738724379) (lf 1035913683047727132) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 981886979388653626) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238713586335814) (lf 7674638249566820237332) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 12886040640) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 112163608428616) (lf 11611185285) (lf 11611185285)) (node (lf 13893198019) (lf 792708309462679560) (lf 13893198019) (lf 13893198019)) (node (lf 1040507) (lf 999903577189629984) (lf 1040507) (lf 1040507))) (node (node (lf 112711552966797) (lf 105558888153099) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450159) (lf 94563772039212) (lf 1450159) (lf 1450159)) (node (lf 1008921229187940496) (lf 891787497707929608) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293463) (lf 7305793463174249873470) (lf 3293463) (lf 3293463))) (node (node (lf 29139004497941) (lf 9150485864056349065240) (lf 29139004497941) (lf 29139004497941)) (node (lf 864795044787617948) (lf 105558753935414) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1826911) (lf 7674539165976971395084) (lf 1826911) (lf 1826911)) (lf 3473729)) (node (node (lf 8043618172539877081226) (lf 8265060165114212745244) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13758931077) (lf 105558888316992) (lf 13758931077) (lf 13758931077)) (node (lf 1621361843598311496) (lf 7305604289999667413014) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3539313))) (node (node (node (lf 13221666949) (lf 15436177510) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 15033172052) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301387) (lf 936833392740794394) (lf 121510062301387) (lf 121510062301387)) (node (lf 141304358756543) (lf 828759099599880230) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 81605370723245044590002182) (lf 9060401236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 139646432886836) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167561) (lf 7231916385199915925512) (lf 5839167561) (lf 5839167561)) (lf 3277089)) (node (node (lf 84022336846697872777953286) (lf 10469425180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117023) (lf 1117004865827602486) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862815) (lf 891813890684928012) (lf 140202833862815) (lf 140202833862815)) (lf 3195211)) (node (node (lf 990878240020267148) (lf 11543429164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 927851487757353094) (lf 8486421118188385828936) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 139653413453998) (lf 7305793441184017317910) (lf 139653413453998) (lf 139653413453998)) (lf 3506557))) (node (node (node (lf 9740205143286557491204) (lf 3624304651) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 630578716770140168) (lf 6376005711) (lf 6376005711)) (node (lf 3293443) (lf 999900283755282474) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 94568200896536) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 1035937872303685684) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510157849) (lf 7674737322161552801800) (lf 6510157849) (lf 6510157849)) (lf 3391789)) (node (node (lf 1677910025) (lf 774704903452196892) (lf 1677910025) (lf 1677910025)) (node (lf 141300197744817) (lf 1144050653250650166) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 828747003763834900) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359063)) (node (node (lf 10671579287) (lf 16643981364) (lf 10671579287) (lf 10671579287)) (node (lf 5436416069) (lf 9371954905720602493000) (lf 5436416069) (lf 5436416069)) (node (lf 111830139851395718072385586) (lf 7305658335394219212826) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 837753097467133963))))))
set_option maxRecDepth 524288 in
private def p33350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41461cb84369f0f0acc7c3475f8fa61d7a827c09f057203ea350c06701be1a843e8868b00fa001c8144fb581be3ed40b0504d80e60aec07d504b880612a2824cfd30431410e0fa80952085411e074904581f20b824d6c37313591bce17f86f2a087049c17f8fce84ab01cc12a5041807602b281fc0e905c540f634786faa07311ec0338397207140ee033903987ee0f4233dc109090a166c33d46a581be1a94347807c8d571aac06f503784e60b8281ac06702f60582819c12902ad40c607280f505c140be34787708cf70ff4033867aa05b03d4077824e9ff305ec7fc502b8d42037a814cf890491409e1a1834b145540961a38a02a0470e6c1e0501d80ce4072810c68f0e19407e083808180ce020280ec03f00f13efe0bd8107055e1bca7cac37105c51bce0338fbf0f3e1bcc1238015000e3e527dfc0670d261afc7df47338f661cca7ccc0df1f32086280dc6bb0d8d3e7e00d80df1f3e19e237ec79f0df94066094901780e2081c0b5474b8f861d2a80ac229054905a6094816882db01c40b6475b8e6e1d6a809c37d05c5404609481548d071a0c06f500f80b20a5c806c22904811a8e35180dea017045416e500980ce03fc054807b200f1a3c34d5005824e057a12ec31104b9400e26385410a253f960398fe4a0030af41b54ff581ea3fd27ffc09704b93f8e3048fe29ffb0d1c1ba4ffb8fce1c9e3ec87269ff3019c08381ed0426057c7fbc6bb0db93fd607282e29fd704547f54ff38eea1cdc34f43df80ea12241cd83de9fe301740aa4fef85760b8a7e3c09b022a0a747e34fed8f921cf27f5c29d05c13fa631786470f8e1f643eb4fe780e204a40b64fe585763e027f1c6110c5d3f863f3878d8fb21e323e4c7cb0f911aa635480de8eef1f643bb4fdf8c1a0bac17c46578c36151432b4fdd85d60bda7bbc2ef069e0c523f1c7e50fc63dda357c6af0fa61a327edc48d01f53f6624c856882d301c410281689faf097c7eac0df1f3e1be237bc7d10ded1bbe3e186ee9fa71b74347c7c30d1d3f2e0358fca9fa305ec1094fcf80d2037c7da81648e4b1f943924fcd8c1a0bdc7ba862e9f9700f403c46998fa61a627e4c6890cad3f1e02c80c09f83025c03582231f82097c7e2c6ed1f631f4c37c46eb80d63f02341c6a10fa21a5a340c75b01be1a0c35546778dd61bcc33b86810d161d647d847558d4a037a33dc0df0d421a9433b867b0d161d547d8cfb100f93f0e3e187549f83088c1244fbf80f200140af4fbd80a63c6a7ddc2d70d321c2e3e9870a9f73028424380fa9f6f3ed406f4fb39f66037a35dc7c30d753ed635d87c30d493ece3538f3902bd1c4634087109f6300241e84faf80b2090235bc7d10d6d3eb6034803f020e05ec7d5c0791f0b037c7c2868a9f5301cc12746c98f661b227d3c7510db13e467c886ea9f4b07cc0af4fa38fa21baa7d0c06f010d1b163e986c48ea31f443a84f9f8fa61a8a7cec6d904293e6e06f8f999f0a1b620ddc09d03753e5e1b782bd071d1af635e87b30de13e560af80791f271adc7c8c7d10d153e3e36d8f8d8fa61aba7c5c6810de53e2637980df0d021aa20dfc09d037d3e1e1118246837f04c40df470985ae037c3848f858fa21a827c1c0e501ce0dba7c0c227049d0236037808c8f7317a4343c6870f713dfe03a839b07c53df6012803704813c2e02a8f0a9ef71954344c7e30d121f563ea86469dcf02740df43698c223b9a1b3c36901ea0d9a7b5cf6b0e493de611786069eef184438b4f758f8e1c563ec87149ee703e42b54f719e6200e27b7c61d0cad1c7e3f2871e8e2f18fc32b46858e2e0ddc342873c9edb1f8c7b5c7e50e253da617c8f338c8e3ccc38b4f6782ba0c0a3bcc7cb0ef11e2e3c587e50d993d963c987a70e593d8e3f2878a9ec31e2c3f287c49ebf1a1439183028eff1f943bf4f5d8f961c5a7adc53b016a078a7acc33b0c9d3d5e16182709eab14cc21e846e897f18fc32985e70fc61f943da44b5896a03a425f4f53804200d41e04f51845608a41974f4f86b60caa7a6c06f0232021a54ec33906662a72787c3a11e1d3d2e337863c9e933cfc68383f919fd3d1e19a832e9e8b039407485649e5b3cb431d4f438cda3d0619c864e9e7f102c1f98d029e7b01d41ef4f3b8eae3ce63d986bc8b530f842d486069e6f081c0b84f3581da03cc01c4f338f961f6a798c22b0c0d3cbe03a848f07bd3cb631285629e5701d431b862707cd3ca624c80fa9e4f04bc2664f258a6e11ca791c6710c793c86313863a9e3f00d40ab47978fa21e5a78ec53708ed3c6e037842501153c6631286389e2f122c25e4f1580de04640454f1380de108c0454f11857e177a787c0a1091e110a786c57d0af6193a782c0a1073a3c122b3c48900ea104c1cd83e08ac7159c07b85629e0312247804f0b80de046c210808a9e1301bc244841b07c13c1e037811b08420222782c45d090e110a781c48908360f7a780c41b09793bfe32383750fae1f6439d4efd8a763bee19e864e9df314ec3274ef78a223bd6323878b0fca1f52779c2871de3191c38187bb0fb93bbe29b864e9ddb16c412b4eeb895a12cc07d4ee98c12184431f85b30b6a3b9e31786550f8a3b963f287e29dc704e40dc4ee18ba20b4c2f74edf8c860bbc1a1831284af08b416082569dbb19042a084c70a213b6e16985d1050d3b6625184a71821) (ReplayFast.packedGroup 6 0x181a88ec3a30c0d3f5604b82b506223f527c8cf910491446e15e837d2211446682183c0a22f16641f1511589120f82889c4d502c144460278fc7053a031429d81e106760b92887c4c50a2144362b784bca217087c80e8f91048d442608e82e2a20f10541f0510588fe1d72881c071040a03ea880c03b00f1423602e908d0f7543fe1c0864ea1fb00ec201844f21f701ec87cd007015543de0108fa09f3b1adc7ce50f5831a3d32879c2bf05b943c615f82e0a1df0afc07d50ed86220ad436186f721da005413150ed862207d40d050eb86b203ea874c2bd0412419237dc2210df5439e2bb84a8a1cb0e4c1e750e384123ca2870c12902e1421e1028071210d437e10a80ab21bb1a6436d50cd8932433286dc49507cd3ca61648f28a1b31ac434d50d79f1a052286ac40d0aee0204869cfd3042943461cd90cf892a3cf2866c665215d415634786b10d76415403d50cb85d60c4a864cfdd1ed60c4a863c44f0155431607380e506c93c6e08d8f1aa187122479e50c185ee1c5439d8374a17f15dc10a50bd82c23ce433e50bb891212da85cc29f0c9d11ae08b81db08d6030a85bc39b1e7942d63ae86ab0d161d6c03e8009079d42ce2b984d5042a3fdc0b050b18eba3e72857c2c90bbd42b62678148a1573d44120501b82c2406c0d150a984121592853c2c906c942961cd83e6a14700a412050a18d1e01f284fc39b07c1391e23e8e46a13b12241f3509b81f20d9284cc49701f51bee37d825ea12f0b2432e836aa12b1db425450938cca0b241b650919f0e1af47d2508f840a05ba846c03302ad422e3478080a0d31a3c03c5067822e11a406250558292137c0b050518c8e412e3a18376a0870e7c303504183ee1d7281dc0791f263e9281ac2c90cba0db278cc6691e3140ae38f8712a0531a24329500980a23e827e4c12902d53f060bd8fa49e3f009478f468381261a0a7dfc06b20513eb631f8fc88b5301d42d4467b855e19ea7bbc48120a919de03686769edf07b47d6425d812e09727a4c10b20953cfe04c90509e6f0adc82147e5812640221b4c63f06d11f862da8f488fbf01d483447dd80ea419a3ecc1ed20691f5e0f68fbe8fa711f481d47d1812641023e5c2b31f811f0e3218f768f77017412047b38c7e3dba3d8c40d1e7d1ebe0388f3680fb019c03e407980ce01e203fc06700fd01ee033807a8a33190428c45158c821452288c6410a21068604a81a0848f01ac12340ad812602b212fc09704bd068e04a81a2834b02540d243d380da0f4a1e8c06d07a102a604980a8886b026421a43cf80da0f3a1ebc06d07ad0f5603683d4849b01ac126424980d60922125c06b04950596034816482c301a40b0416380d2058a0afc06902bd10ce04c84328157024c05540af812602ba17dc60d05f50be630682f885fb183417e44d18c16134217bc60d05ed098e04b8262886f026421b462f8c1218ba329c63f0ca50c4e32183128a2f190428b45138c82144a18cc64306310c5e3218316862b190c18a46558c7e195232cc63f0cb1098604b8260810f01c404347a98f961ea2391c7cb0e451e9e3ec87d68ecf1f643b346ff8fb21bfa367c7d90d9d1e163e187848d631f0c358475d8fa240aa3a2c7d10eb91d0e3a287428e5f1d14397471d8e8a1c72383c7450e0d1b5e3a286d68f4b1e9c3d247938f4e1e4a3bdc7a70ef51dae3d3876a8dab1e9c36a47ab8f761eaa3b4c7bb0ed117fe3f285fe8e6f1cdc3d847a18e6e1e823c4c7370f111dd639b87748e9f1cdc3a7479f8f3e1eba374c79f0dd11e763d9879c8f0f1ecc3c346df8f661b7a33cc7d30cf11d263e987488dcb1f4c37246478fc2191a3edc7df0c8d1f5e3eb86468f831f74323467f8fb6191a2ffc7c10bfd006e33f801a8cfb19f400d46798cf2006a7c3c06b1f0d3e9609380691f4942060f590809fbb18347ee50038c82400a32bc63f0cad3d5e04f8f569e0701d47814f0182363c02221c0a10885032604d80c8818b026c0624eed80e63bb2129c07304a50946039825084e3027c13843e180ea0f820b8c07102e102260378088811f01bc04740c38136030a060c09b0181031e04d80c682d701c40b5408b80de022a771c09d1dc506e604e81b8836f02740db41bd813a06f21f1c07507c50f9603a83e49e5f0e847974f1580a63c527dec11b1f79095e0398256a11319ac327508785923f6a842c2c901f5420e0c382149fcf05cc7f35081812a04940e181a0a0ff11a425c4fcb8e321c0e3dd870283bf04247e5416f80e205ba0eec1df0c9a077237dc6e70df51c2e158810d06e60b5a37cc70b0df141f633983391ddd41ee2e390798776163a802c1f500d60bfc802507780ae053a1f3c07507cd1cd63cf8734871b19243268386870b0e3432583848ec71cdc3b14f4d80a63d32043c051010d1b0e3e886c2a0eb024c081827f008a02a2373c7c30dce08ea127c0730066093a839c2a720e304541714f8180e63e02837c22720db0b1c7d4506b81ca03a42b64fd59faa098a783c0551e0d1a9e03780530115037e35380dea0d310740455067823a122407d5065823a418e24580faa0c300cc01481708d071a0c05649a593260d2c4d240878312021a82fc2bf05c51ace3d986b2a0bb0af41b7505b86e6084a82cc0971f9d415e3a8868aa0ab019c04c868120711efe3df87450e860de2829cff70431)) (q (ReplayFast.packedGroup 6 0x7429d8156a5570adc37952a983b2030286cc1c921b137ce9548df3038e3512954c1c9038634ea0bbc07500e237140bb8d8c9f6f0bfc15b8fb6a54f0cdc1b552a5872e10ca951c1f323e9323607880ef06f60db263ecc7d191e31e40e28c8c98fb31f463f81c7195931f60e481c318f9436605590d902914a86013801d02e6055464851478032001c8a3529f808201ec94ec3af0e921a3294dc3c91b453246038806f1921452e8a580aaa1830ba48605139872644e2467c07500e601bc1f9840d19a9232e46588cf09be23a2465c4dd09e2232a404c0f301de15aa401c803101223a427f88ca901313a427688ce9007202440184e5100d4a66427885709ba212a94bc07500e201bc65484d71a014a5626b884e9b1305f46504c919aee3624648807100de05d46504d8980e235dc0378cba9aef36240bd81811aed36266c481771b81059612686bd02c94a4e013801d02a94a461a587b3251f0dd4946c7430fdd46a619e91a8a51703c407182e2a5130a3c16e528786660e2a942c5350c9d4a0e03a807100de3754675817b1c694a0603a80730b6549fe07980e3097949f6348875707ee0f3c004807aa4f70abc7df46778cee092293cc605046549de09b812d03c149d619a832aa4e714d40f3527187260fb41e750a1895242843b8526f809e044c044526d88f6111c21983ad0e961d82935c46524d30e7422152678a463b9a932c3371df1498e28781a4a4c301a40fd86a8a4bf1494787525d8566093292dc13502e14966089808a82b3074c0ac5257867a078c89d812b1dcd4956038806f0325494e0398251005e03ea0e5c78b03954946199864e9e8319cc7a0509d88524274216524f80a20232926c43d08e9492e2c8858f00c2461a924c7c10ed2116a288c5430a21491e19e80bf054949161db83bd0071490e1a58376a483016c064523f8c1a3cca91eccd11cca0fc4733523b8e2a0bea7c8cf9100f9373e6e78e5f05fe3a2a91cc53f0af148de7408d6104ee3a4a91ac6270c4a177a919c5c30b1d48c6050809d0a6a14b2917c02f1f5148b617a8606a45712bc2c452299dca19526bfcd891afe071468c522785d204fc17c522585d20be2905c33b241546468c886469e673ccc7ee52238cca0e2a910c7c70e2a3f7290fc5b50b213d9e3118f668efb1c743be401f803e00bc120521d8f4a15e290dc7c10d0e179a90cc7b90f8103ae15280eb01c20b8a8a4c4812291485e3e086870bd54856050809f0b99484e32187a69ebf3d7c3f452118b9e1f6a902c71d2409483e1758f68a00f00ec03d90070fa1483630b82ef05f240ae8158302a417026c04e853903c548260e481c31a7d481e326838ea40b1f3c317520380b60312142c60d0e2a1e9c14282fca40308c430351ff812e0ab435451fda3160cf406151fb8ad647e607284baa3ef047425d51078736441a8fac1271f6947ce04c84830eb947c615b81fd0ea947be081810d18fd47b62b985771a0947ae10f8238a3d315c42aa4e458ae215dc72251e7822a0a4c06251e584020c940db51e38c3219528f0c49707c9477e15c82e0a3bb08a413851db9ac2010c6d247e38fc61f128ecc4c50a25475e22484471a3947561698efea3a71a1c3e65137a26e0f3a8e8c17f1a15473e7f08512a39b0c2431c514588fa0fdc8a283d4a39700ec22480aaa393143c2194d4b855a0abc6a551c78b6209428e2d007015142b602590aca387027c16180faa383133c28246af880e133c357807aa37f048c0938d0c8d5f1abc0a451bd826e3b9a7dac0691f6940f681e8ffea377088c7ff51b985b60ce405b82a48df30ab416b86f91ffd46de156822104ea097a8dac0f901d20944011808aa36707fc8d8c13102e1464e24791929f6f07b47db8162a35f080419282c306c946b61928f56a3570d0412c832885cb045406242df85ca039c16f473d9eba1cf28d4c53b017e079a8d3c38f040a41728d1d1a3071d469625284bea34743a42c451a18a72160a8cfc6710c9d056609581b682a705640108152a33b0b0c1b6519b8c161f028ccc4990bbd465e08b84baa32b0c1c31c519387420f828c8c6d70399463e30687c0a31b1f0434385eea317045c062518980b611948c3c39d07814616174871d05ed460e3bd87da8a33152428c5181868e0c5a8bfc63f22fb173c33f51578b9e455a8bdc6730afd45e6174834b060545de2c8858f00c20e7c1e051758e523d747ef517384d63d1a8b8c5430a2945be2fe8318a2db0b0c1b5516b894a115e2e78456a2d30cd4327516785a60a228b2c1450399458e39286cca2c31e4c28b515f8faa0bac3928318a2bb09ac194515b8ed21e428acc2eb0631455e04c8093094a115a8aac0950126083c0e55153898a145a3acc06b0eb23f0c7c58755002209228a8c0210481453e299852ea29b016c061514b8d321d4a8a4c39707fa451e1e89145a0ae01f28a1c6b70d2d45060e480a8a27f0104084840900f90d4e15883730d521cd41a9513d8206112c02380aca27714e40f3513980820fc41e89137a0ae01ea74cc3fb080e3a6289ac5310a6e06e401080c2a267013c061513183fe04c40db512f8a463b8a2c3c5870c92160286ec0a921ba0852896c1191e270154789512b820a011c22780aca25306dc0dd81390a51449e08e82e0a24b14342b25123891615aa890c035025a04bc1f3911f8b5a) (ReplayFast.packedGroup 6 0x377c7868ecd104f064c26a880680cb038c0e0801d0182070c0c08107007a03bc03a807300e201940138299053e0cd40db8e1f1bf2382470e8dff1b7e0e5480e812319f61a32402c31b100a209a652c1c9194933ee04b82230cf1329608080aa904f01bc03a8071194a05e409d882699cb1ac43634ccf8392437a666c44b0155201618d806f00ea01c46528cbf02ea04ec0c988049993010c08090d8991b0bfc3eb48ed82f623ae8698078919709fc0564875a51620ee1c190fe90070d2c8f147d181de009c77383370371160638e82fc893f127c67584071d4d127e1fd83ed19d10c6e2c083e90056007418d85370a720f04013801d02ae01d4037849f192a101c6d4449f87f60fb4649431b87d201c4037831b0326200a18dc58107d20c6c07980e3255a12da18dc31b0a7e161c3e8849f07d201d403888cb081a379426a88de8fa314fc2c383e91196134c46f458186361f4441d88750a7e01bc1f984d30b023234474487580ea01bc29f807119fe32942b884d50b0223a241dc07500e20fec20688eb1bc91f4647683fb06361f44476883b24fe14fc1f480f301c601d4039807119923734203841109aa233c73888751ced332618d87d111da0fa407980e300ea01c40328cc91ba2101c2088109055e377c6f4858d097237246e2845d007e061c0f88de300f247cc345487590ea12e2664c8eb063532e63178f7505f132be08482af0eba3ed4345800500f120ee476807510760c6a476c8ed0635310e1fc840519e923b603a807100de22f465288eb89aa213a45ec4d3109d21d624d858d08d20aa443a864f0b6a18d4339866b11d622f44768ee123a63f8a467c64b0b05209e0c988068fa30c6c3e888cf1886209a646c5731981310e1c0928a919f192c29f83e901e6038c2c184bc8fa30c6c03a807100de1f4465c8075107701c403783fb1baa13540bf8199100d209e03a8ccd0feb0fec2068eb08fa3193c1c1928a8e13101c2088ece893f14fc03a807100de32fc8f68ca509aa23a218dc49f07f60c6a375c2231f7d0c6e94c849f0e120fa403a831b080e10346678eca863f0acc375431ba532127c38480f301e201c4037831b03324a0c40384eb101648d431c431b893e104494c87f50af61c2403a80710636392c6f4810702f607b4327807100ea37a40398e77063e4aac763431f86f632343f9830a8637127c2039299256a1fd42bd870901e201d418f8e4106363a6487f9108863701d40388ddf00e639c43eb82ff1d7e0c6c1bd864e863703c407783650c9e01d419a831b195e209c74382771ad10c7e07183e901e612e42229299256a127c3fa857b0e121634234864f063e1f44467833d104e0b4c41d48cfa56a009c00e81568fa3009c00e833b02ad0c7e32780ef00ea01cc0388027003a0c7c928833b06f60e040ac814f1d2a39846e88e311ab2383c0b982ff020e00ec81d431f80ea01c49458dd11c623564729817f020e00ec80e868d0d321f44055827304f607040e28e79067e0c7c70747f58e120fa403a8407081a3b3476a92bd0b051c261fd80750e123acc206857d1d611c2633786730615127e94c83e900ea01c403787090fc233944678cff194a340c1ff8cf50b1a332410f8ccf0ce619ac337928b197e33840878c43093e1fd2621c06f00ea310c432836910c11fd615781ed00ca0bfc1b982470fea3e22672c07500de1f841f483f307da33e4667866b0cde21944308ce38c223f8c3e28cdd9dca194a3f1c7e31fc5333e2c4802b003a14dc1e04ccd80ea01bc665cceb07e633b2384c07500e201bc3848cb999d6328465d819925651c261f480f301c61c2425c4cb79a060fb467e4c7f87da3382384d299256a33943848c7e995f038c00e92a898ff31fc2ca4c898702442263fc027003a00a43dd8c7f1e191c2694c92b519ca3c343848027003a00a43dd8c7f867a055a384c7090b211fce31286368e1311a422e844525324ad4672857d0af64abc077807500e601c4037858d19f649443848f0d06f60e040ac8cdd19c2333c65c8c9f19c6321465784d70902040479b470986e20b2c384833905511c26684806f23de03c403a807100ca00a413887f30e1231fc6448cc9193a32dc66581ed190e12047cd4c89808a3eec0564c8782fa07b410c4c7f80e601bc15782ad19991c2603791ef00ea01cc0388065190e31fc6448c7b1a9607b424087089a1303c4037802904e609c46848c8104ea320a67dd2b50b1a11a422e929919ca03c403a807100de009c00e91091e1a4afc19b8335029e05cc8fa882719f64a5c13f8cc909ae3272960d205244947d603a807300e201bc0328ce1199e32e464f8ce3190a07b426b8099090204047db8cdd063a0c6c6578cd7056647d295fd2b52532339422e8f0d01e200a4013801d02ae0cf413885cca52f01d4038806f190e135c63d4d0984ee09fc6614cfb917a0b4c43a4ce587d203cc07880e300ea01bc680929707e60fe41f68d051a1233ec2c692bd0b06192c3399109117a12e4672846905a60aa443a52bd8056007423383c0a577434c80e52b98bea0be295bc2ff1d85233e03a8073119e39d276bc40d08223b5a95ac06f00ea4ad464a80711af2064c0bf8807100b137c402527f87d249fa95ac3fb24aa01bc0388c8b191e4ace0be84d7100d4ac63ab8fc31e721d540078160a55f15bc94c52ad804e))) (q (q (ReplayFast.packedGroup 6 0x4bce0d781e2a30b461432352f189821342977cef10515116605387db0ed61162976c059018526f627089bc9387139c4e152eb85d24b8a974c20f20a12f2e16582a091d323a45e54b1989c22c62973c34b25794b9608b80c2a5c708d417b52e1899606d429545f78e361c743bd86470bee1342768ced109a1412e82587ee9f773eec33352df96c60d2c61152dd89c2272296dcf47065208040dc52d981ee0db28cfc339233d4b5e334927a91a3019446852d5833e4562969c11b01154b46337864ea59f18741a58654a59b13dc5fd4f6b9ed6432a965c6430c1a483a964c39d0b1d4a0e2db926325061fa2963cf6d0ca94b161dd9232a5870e9c2c752bf83fe04c40dc52bd8d0a489295cc63f24f94ade3d3867f0f8e3d7495c862ea56b083c0e752b38b82163a8c1d18309a1498e30c86529ec313d493147e189ce13f45f14511898a14443088f608f631f843d84f619ec218ba957ce7703314ab68ac8f6b1fb94aa6257857ea52f0eec2ca5295877e08fc2ca52838f923f8a58ac6090c162c5293fcf5d244949f63d387c71fc549ee3128666a4db04ac0ab526789e213cc26e8bf2a4c713c426e893aa4bb139c4a25259869e1f0c8afcffb0ca93b462fe82f89c8b190c8af4db58c1605148c84d919b6a15c42bb8e45099e36426dacdb51da215cc72152578c2e2b7a926c4f309ba2c726dac4cf1b6a15cc6c750a18216428291ac53924ad437608090dca16707c485950d5821643527eac1f51fa9444608a91108d031214340429b821a0a6a667c101199d47fe085927ca3fb0e5493651f180d647c2841c107210547ee24591faa3d311fc8f4514582164512890c49722413dde0858f769bd3026c6f448cb808a232a67dc06b19f51c261fd8708a3eb07dc93151ef8a6649328f5c03f23d5431e08290c6a26b14e489a51418086450228cc4c70a3143f608290fca3db063c184425d856a09723f2c03b0fc90da630483689e5b3d2c79650ff8a6a43fa684c47b1a1123b610188eca38b080c6b44ca5808632928ddc34b0f65424e1049092a28f045c8fe47df82321f7a7a7c3331e9d37e61018df88fe719a43f95133809e4962897c203225d11ae02b846aa1ff06bc29650d9835e42a62958605065d428e04a809722b141fe24c9069858a03ea81ec63f0f8140ee31f864111e53fe630686430f813eee30183289f3716dc3174f898b8218da794cee50ec93b5e24d85889d9f0aec12a4ecd844e094a763c4430b993a760bd92aa9d2b042433b4e899f2601ea73cc39307a539de0b790e10335398608b80c69cb709d43854677a28e19da729c4992151392e111925c9c4319ac3334d7780ba055a650cd77194235dc0be8cba9c1f04742c34dff8b6e29223f0cdff0fc1382608c82e28f6337fc3d88d069bff0fec76b4c9f8076327a6fcc13924cd37a603781131e51379e35e81629bc7013c21292589bab087c15b82469ba3044c8994dcd80a204a40c481509a130e54223843299570dbc1b68333065d32a62d283e2993f03fc8e28078993b04e42938ee698f708048d84bd58b4e09525e0c04d08020eba476c4910a4a15a2474c8e9178213845ea48e989ba139c5e248e584d60a822fdc6550fd21c8c3d483010bf6168246fc33b0cda0e2245ec05b01811fee27184e909de3092340c09500da134c0fb868124e11fde02a84230111119e047808d01d2009479e431b8636239427388de863713cc27088e880cb3424032831b07f601c403783e907e60fb41fc8ca7194632ac476846718f6327c93f87f7117a32a23fbc07100de04ec7868193193616340c181c9193a1fdc13f833d0ff5372629d81e68537072414d4dbf8dce1a6a667c043199d35c610f927a9ad314940dc46fd9ffe1bf48ff4d4b899a181a684d29500c9340e14982e091db03cc071907e91d71ba411d446781e603c40719109097212f417084671e81209e22e84b8900b07ec18ec4d902c10b7622e83c0853709fc054421b85a60de20bbc29b05b9019618d880500ca04ec0bb806f03bf01c4077c1930ff1019618d8805007a01d40398071020e060403280ef063a209c0f68dcd1bca3744201840f094e077c6ef8de90d1a1a4437286df043601c403a80731b9a16346e4821f05a608ea413c8050636041c01e807500e2209c6f292af11d9209e402831b0302041c01e84a711d50c76402840d01de0194402831b00ea01cc0388eb11cea3794091928b06e20df495b8ff881df0194402831b0302041c07780e300ea01cc0388027003a07040e481c3104e39d46f28d6f1c4207b406081b704e60c3c18e8fc70526396c744901d043e0acc81e431d804e03bc0db830f00e201d46f280731cea3a7418e81df0de61a2c76186f723ca46ec7444827881a20123e8c53308e50c7603a8027055e0adc1598e9523ca39e2032c3e901e603c407780e300ea01c403281ed03d607bc0f88dd51b7e376c6f388270fa20dec18e836b0ab212f2413c06503da01c403a81f11bce3c3493f406587d203cc07184bd100a0c6c0c08107007a019483486dc85bb007485140658ade201418d8181020e03c407780e300ea009c10a8219038207241b880651be606dc4138335063a358c1b982dd1ab1209e18d880500ca07240c0813b00e201d4696806f1e1a209c6b840658382060403a806f0276038c038801d018611a42308065080e) (ReplayFast.packedGroup 6 0x38c01c81ab03c524ce1bf826b0b9a124c217833d08860e742ca858f046a16d449985390c9e19ac60a82e7181e0a7415f8f1105c6170c89d81e302760674707853f19c643ac28a878f1eba1f2417d92570c5d43ae9668c22981f09ac1bf85cd0926110c1ce858f067a24cc29c864f0b2a18b418580350056028421782a50166303a60ac33d1e8e0ca40d39034981f19ac2da8c0f21d60cb40ce81a703a203ec2ec93170c5e1f1c3e2878d1dca454c60a8fbd0b0e14fc28a4c15833605ac6508bcd182a4b3c48e51a58dee1b62875d0e3215e161c2e184b8981f19ac60785c32759303e857832d03a24d2c4a7493384d617342498443073a0dfc316858f00563c3c19e893301ce02cc15291f71c12303c2ea8f75884e172261dc3291873198c3034c2f833a0c8c28a853f1f75303e073862d0bbe2fce2e187e092670dfc13585cd0926028419e8933160f177407d836317e524ce316833d0cea45a43c8832d215e170c404c62d0fc11e4619e81a703ae03ec15f82a486ff09ac2e680a1128220241bf894104d617342498933067a02842178b07088600ac1ce924d178a163c19685b5033a069c07d82d9054a028c0eb919f181e4c3c28b87910f261da43f68c2f187245ac61e4c39a74a4c643294c2f981a473c6094c0f987230bc6078c3b0a8a186c2e791a486ff250413585cd092624cc1bf860301420cf405f853b252a491c21d82a71e864d0478892810b86163425e8476978b0d5c8754b07928209ac2e6849312660dfc0508809160e4a5421d831b26812026499833d035e14d4854832d1e8620248714b078c5a250413585cd092624cc1bf82e7067a0284217844300560e742ca858f0fc208d42da9233183a493498b8bc50c5e3dd4583524d8bba0d6c07d8bf3834e0cb25e2d317215e0cb40ce862f0f8e1f343c686870bce145c28a9153098e15c460b4b078c5a173c17b924d160d250629c8f4086ff028419e8f470652069c0d7835701f600ac221926506fe491a499c33d01660b6c15249319262250427c84df12a924c660d894d09da2fb2497c931125e13e426f893292632efc5da84ed126124d649a8bc4979b2fcc2708bf309f624ca4a7cbcd09c213ec4a7492f925e138c5db494197ea138c4a04ed79dae3b829d5c495085530564a684ef18352fce5df84ef12612f364a384ef182924fe9d5893f09f2138c5f94935979a138c49a4abf86160652281c4f70a062512556cabf09ee13845564abf957e13ac55553af976a13ac5df53ada75a13dc2708beea75b30542758be4a75730644a584ed17d524fe49f84df12a5327e13f8c9ea753039c072836ca74f3c2c2c353a58c3618745b953a38ebe1dba9d0c6270cde171431b51cf8c36152426391cf0ca54e7e337922aa32b19bc8ca539d8c363dea344c34b0d12478a9cdc7e70ca94e6619b8363034e0caa9cbc66b272b14e42c4530f898a4c3a9c9c361058a0ca2255c4b1095603ea9c8c1af06554e3e2fe8512a49b139c9268b0ca71b139c2798abe96db185430b8b6ca7173fcc25446fd855a1bf29c4c4fb09c225423bec77d09a11ed691487b4a70f1a8c3af8d08952f186c30e8a96a70b46ec7b6cf6d25ed1efe30d861d15b517be3df85eea7071cfc1ba53818e7a0be29bfc669093249ea9bec4910ac9426603a9098a6f7050c61551cd8cd218948e6536d8b1e0184120536ba6d62f8c2748938927b4db45f884e312791cfe343873ea6f3171c3f95377893215929bac2d314614dce1698a34a6e33e343a9536f85a6486290bc2d3242d4db626f84f912a14dae27284ff12894da61838f22a6cf1514931536580b607923cfc79f0b7d4d8e922858ea5c70b9c9715361a6824676197919d06554d7e16985e8a6bb00cc01b84cca47748ec3f3535b8c0214ba9acca550946291a9a4c03726910b4616882cd01bd4d5e4f1935585a628da9a9c0e90ad519663d387e70cb12c3e58784e1162d30ae1748f68983b30742798a5c983b30742708c2aa3b308d42c94ef59dea47629a8c023006e0f022ddca610b7629029a7c6170c262d9a9a3c61d0ca917ee30e85faa4cf2de42788b54984b0ba430b830096cb2d9427b8b508fc3309493387e1268d4d360378198a69300cc2669334a5fb4d041944c25984a4bf49a4534ba3660652612cc17184a13ac5f3534997fa137c6185347983213945f553178c224c5a9a2c6170c2a2b6a9a1c32b065a027c9a04ec9813a027c1964e3fa6863b242bb8e3ea68715cc2b88e3ca6830bc417980389ed318347b4533f86b60e2299ec475022e12f299dc2d306e94ce60a48f8f04294cde336835b0ccd4cd61788606a667170431d533185ce0bda947d28f0ca94cbe2d9932d892e3cf2995d2cf06964a3a994d2e30b294c9e79882409b930cdc6e453258e760de20e7c20f263e073a991c13b033a0782990c27f05f94c7e30686d10dae3d74323931d8bf20be298dc34b0cad4c662a4854318614c5e309861518694c5613382a69ae304346b85313841e490a8c2c60d23094c461a58efea61f131c60c530d8c9a14e40dc832ea6171314984c4c3185d4c1e30587a6a6071c7498153058c163bd2981c5f505ed4b9e10792e6a603136469252ff8a8a194a2ffc2e90c4217fa97ec4e109ee2fc297dc5270c0d4be602c80c8a5ef0ba417b50d98a6a0cdc86c52f5874a181a2c0c5810c8d)) (q (ReplayFast.packedGroup 6 0x4ac603492b09f13189c7c4536d83da2d92992c403008201ea8ffc6f10d2201e40038248a26f05ec8ff83f71e721f6400b8005226d4c860298f70850b4c84141c64505060a1499253218f4e19fc39d8f5d26420de29b5c2db05b203ea9a5c05f223149ee164927aa67f067c2895309828a3f7a966c05f07814aee1629393065a04dc0dc435d86be0d7407d52a386664cfa940d381195d49de2a187b2a4cf0154046525782260312570c34715c14936362868ca477131426852358a7e160a48cc34712312d46104836a92a32d444a85221847a16425edc1e703c604ac7f84b7f96fe2f6a8c6c03903564d0a8bcc347258e3f725dbd3af09c213dc5db515f85d6431a8a8c27506e92ea63208643175143ae12c90ca9ec302847b050d584120caa863c347062942a6891852c8f2306b43c84c0f8b22303c833c0610b1d409e02390c6a04b08ac9b64f7583fe04c40b54f6d84023b9a7b5c03322a13d861ce80389e670584007875c96cb048c0b043a5874a110a5a8cb6509fa2d42342c68505ed2c563068b149e53041c0f592ba9dd307440cd4e45892a0f8271bc61d22f1364626c92a296ff2ec41a18b7e995f0d1c1bb4c71a61e4c246104b55835214aa5a8cb4d16a213cc5aa4b398ba62962497c92f16712ca61a38b289877174c1464c2f942e28ac1a18a3c97172e2c8128a04982b04d43034c0f8b9a40342c84bf380b6419a5e6c207033112de24584b697170d2c1a78a18908301944204b8380d632ba59fc18721a92ce65c5834f16912cbe1a387171ff60c5a49acbcd12692c961a3915f062d2c1e3068e4492af0d1c1a58b2e92a3499c5b4492d868624b24a3cf6126d5251617a904292672e0c1a78b3e925f0d2c1a38b3691a31c8c3f446758a724b42097c12d025e181a318c53b08e915a629a85288a233f741a38f6a86ff48847f142fb9eda4b3a0d3c2fb0b2208f42c780610b9a0e740d380a1067a144429a837f0c9e19d42b485350c4e4a043039277007115a60d385cd05f6163c2c88061047a144429a839d06fe124c05085df01e203d401c81ad0ad114461ce849301420cf4221926b0a76491c15f82e301c600e48d4812b03c50bee17d81a70b9a124c2c685112566168c015833d0cea193c29d85cd0a6a110c01a823d074a48b2288c5cd0926177c11f823d034e173424980a101e2039c07a82bf0592144429a8441007206b426585698ad614aa288c33d054a491c25d85cd085e00ac2218569006a0e94288460184463f5228ac34723c514462c6823f047a16d417a86070c1e14442e386310c66022c85c817103b614544998199125e25142a48e911d4a0dcc71b4511a48e08d4300851114ea2a0c4688a1514f6150c9c245118c5e1f1c38a8fdd25ee2ccc5988b390a222cb2300c9ff13f627e4500851113e9069e2e6802b05f618040d348d398e2463222bc4a308ad1e46265852a8c0302fc923843d057e0b8c072923485f70cf415382a10166417a0d3c02b067a14e496885cd092608d411e823f034e163c1ce844306fe0bec300879091530d0c86046018c1a22a4468860121820d0c1a58bb08c032dfc5af8601166d23463068bbd17b62e2c2e7863f1e6522a644c87b7204e43023c8cb1508aa2bac57a8b0b164a180632183470b9e3bfa22ac9f709c227d21bfc49301421804265803901e24a042ef42fb867a0b2c15280a30b9a09cc015853925a208f411f81a70b1e0e741d3830b046a10bc17d85990bb23ea43c8837f0c1a17842f284551452295c321924888ab1edc44c92f70e321c4c3b48ee508aa4b3c52c48999462138451947b7941a13845054791861609cc1bf85e10bca27bc4f589f31402115479492ce86ff39bc3e58e80834f124c05081a708820dfc30084cb007201cc03a80f100ca177c2e188d111a62264454834f1dd10dfe220853905f6168c303927705e90bee29c84930142177c07880390c5649dc30341a78926110c01a83a505ea181c2d1862a80570cf4135837f005606bc29a90a921260cb2015c1a704d617342498c0f08860e941ce858f0b6a16540158f0f06fe028419e87910bba17545838c3b01660a941658e0923ee251c3248f750b8e25441738235085e0cf44ab8bf30bda1edc38a878d185e3b740ee813b05f627da5f9c4a7094a28fa4abc64113f6295430685cf243125462e38a7114ba13c452249478c9e19a47ba4791834e09ac2e68493181e110c1ce858f00563c3c1bf80a1128e1e4495989508f230cf42ef90af01ce1e441964951867a254415282bf1c1247dc21387e092a30cf40eb832d17e642ba4a3c1a706fe09ac2e68493181e110c1ce858f004a0cf432786752566171c31a85df1e2242bc25a80e701ea0a94196808b0ad206740e8819b2366145449991cf128b328449d895109e22512499c19b126114560cd8ca112ae36444a341a784d617342498c0f08860e742ca823512660dfc217833d0a724b443278c150cd60b9c0d3829d057e0b8c89d81e30276067453a8e0f0a7e2a0c28a878f0f263d743f682fb0ca6187456e41a786fe303c499826b0b9a124c221839d0b2a0cf429c92d10c9e3054173866b046a00ac05082a5016629d45418539142a27fc30e90eb01f6069c19681e1068204ec91d8654a1d70b24196819d239e29b2607c37f04d61734050833d017e14ec94a924708760a9c15f823d05c6) (q (ReplayFast.packedGroup 6 0x37060fd81f71b8152e613a8d14a96f00fc8a454ad845a089ca5694b586720a9aa59c37d1a3152c60f694af82e2342aa56c22d044e3fbc15154ab844e3444a5680232956022aa56c23501d252a4a55c41d082e164aa54c0371e79529e79e80e901154c068719300a0c712148318d24a94b109404754a38bca345aa50c10b00f9527e0f78d0ea93b3e04688549b882e51ba00cc06b0d563efc3b18019086d4a2607482c325111bae04b86eaa93334548d78d0ca92f07b4a4ac1eb1b833704685545f8412122c037811b2386517c8715063890211f46908d230142418aa49c45d1a393e4600180111f2152462f28d228de7342c8e886f2a91f08140b78d19291b06341fd8c78a917343c0f58dc1a36634326bfc08f1977063468c4bd9853a2fca5d7c5a30c0d2dfe20a8ca896fb0cf405981e6968f2f646bf4b35868e287a49bcb47175e0d0c5be492d968e0d2c1a38b34924b23e4496893691f323e4492417f997605fc6e0492f925e2dfa5c3cb45069e2e1a6bac17f030a061c6ba4fd1820e3f4248dc33512352d5629a8b54a91314ec2375487a3ae36b26d8d4871b62112c6915487889e111c69054858622098aa41c1ed09ae058a803c0ff200d520602b8156a8ff1dbc3af8434a8fb017c0ab547b89ba139c5315479892e0f9aa3bcfb525622cce00b83ce92373d1c10083289233080c28f81ba91f3246448d420b841623e2108c60706421732106c34706962cca105c20b042208344b1420b946e082c4b748f9921e240c10788f8a8eb04dc0db4bcf91f6137c47e4b2986962ca25d2cb6b173a0d0c5e34b75974a2dd41a18bcea8e7174c1455471823251be02a808a88c7118c28e9414a023017c808546d8826163aa35c0a1013e027419683310c9a18142975469828a3da2a33c53921114a063088f7a9a87350c8dd51d59eca145a6f9c03107cd35062e891d4998b029c22d4c8585d64a02641cdf31a8132066418cc5190209d46424cc584ee09ec66254658ad614c42974cd7838a0852661c09f013a0cd41964c839906330c13f8cd6a8c700dc01a82f484cf0cd40da826725f906d601c81b52685518601a826b05e617347a38493036a110aa2fc0a10b992396135833511ca517615381150185486630485b72431516e24990aea8b305144af54578c2e481497b54558d76051436e90bea8a71d443c05057a0ae4f32a28c21f289f0abc124544d8ade12eaa25c7510e8d5126234914ca29704149e6844922952d960fc8b64a88f042c9925445899e296a9e0c04b2781510e09591c497970d0c76f837504b22f2aa20c3430c863bfa864c2eb219150fe320867ea87b19a47c450ff887a43fa86ac20321a950ee0f981eb193550e62ba8216a86f019c08482ad01bd50d601b802f0052008c19b92fca043408480e5339824607b499c54338a6214e40dc54318c9a0a9292bc04f24ad4bee1a782ef062537b697d832e9a6f09ac1968329026e47142e64bd997b237b469b4d3384fe006400486ed0dca08ea5ecc1c91a6d2e260e481c31a652d1e5ec8b89069e2d1aa17c4d726d94a76020839508964a74946c0ff00f9490e24483e49be319b41ae86669a874a349214d399a72071c0e18d429a7334e40e48df09a83350468f542da18650ae012808aa85336040e28d8a9a8336340e28d829a6f35040e18d36a84f00d40b849b787da133c4db4ded838e37b2a12c053264d36fe022827f1b7e232a917d22f01f5508e01f807a8e1f1b7c3874d89830e3622a10c03b0151507e0938160a83b049c0d1541b8676078aa0cd20104e1505e248852524d150562489268a82707b40bd93a4a82308b42d38250a81f14340dc540d84ee0ab416b540ba4023d5a810d02105ad3e661588f989b7b07bc6de540988260f7aa03c39709020f42a02c03b00f5500e07280f70971500626b893aa7ff0bbc18a53fd840e05ba9fdc097012a34d237cc22104ea1be24a2c037006a2512829c1ed20a6057a9fcc1751a314fde10f8248a7eb1d3c34f53f3867a19d29f8c66f0b1142fe08790bea7df17042c842c1845a0b047d44fef82323fba9f6c48f07420f9a9f5c41b01151d663ac83d100264fa600c8fbea7cf0afc81f8f10a1cf0fcc87353e5858e09524bed3b112f94f8e24884428f3315440d186c50f311eae3d587eaa7c3110429452b98c124ae29efc0611ec1465e2309196a7bb19bc31b45139eca144a9edc50f1bf93a561578e949ebf18747af87b2a7b30e54026867c8d4b019c35253d7807a04940e181070346493403d53d587ce00dc12953d383f613545b253d1890a49c29e7c47d09ae49c2831c11b00de082483153cd89020e5c1e753cb882643429e4c12503d6068a87dc407089643ea9e3c57303e2420a9e2c13123891abe01e86aea78707cc0b053c187260fb49dfc4cf07594ef608b848708c2030c0128442a777042403e4345868a0dd29dcc61b1ebe195a9dbc60506554ed69468caea767067c80153b1828a48929d7c2eb06294d36038934ca74b041c1098fd300f5474e8e9862ea73f0bbc1a18300a2bb0cd48ae52a98a6e4aa214dc04305354db60ba936ca54719b49514631817e18c29c9c537273d37a61048de891cb0cd447248cb8206232a9c0c66f234145060809140a4f719a493d47918a6a1e425d4c63f175141560bc90549f6f01ac7db4fb380d23eca1a9c1ef06a5) (ReplayFast.packedGroup 6 0x344c0f480f5090a13644028b831b223ce468b82b30d22345480e94fb1a213a261f4841f0832347468f80411d122012a42c1651a4e00a468981e901ea0adca7e8d0b03fe081c6868d251a1e025408394f5290a345ca83950b0db25412a85c0291a2601ac0f491f30eba34842428d1f083254261d08ca8aa0f0dc48845485a9ea53f46858d0f020e081c69281e906e65214a82c57304315216a7a94fd1a16343c08381ff1a1a02541038d250052344c15b806b03d21b6436f875d23fe12142cc94851a3d540e38595018ba2486aa7ed4f30052344c17f81e929fa40140b18d0d040653fe26a8d24a9fb1afc7c580291a260bfc0f480f5255637547c381091a22345468b94fb851e449a0b2c1652787041c687416582ca00a468981e92786347c2cd83fd0eb20adc68d94e7063a53e67c98080a78753d49e154e7840a47429e1d4e71a4202640b28e9d8052344c74e8d2508220204345868f0d6e47c468d82050402342c68684d5237e4f0aa73c0291a26059479784131a3a01043ec82b3296b172c68a47d9a9ea00a4689806b03d23eac04a8d0d03fe0804a5a416581ee03940678e9d1a4a120c69087d907d210240b247d9819e3a7469284851a3e1f6434594f501013a760148d1303d2081c1048d0b1d3a346aa5ac6f31a35092e06e80291a26166c242824b1a4a081c1048d0b293b0bfc68d47d99f461adc06e80291a2652742cc831f0492092c68a8015296a342c17f8d1b0412343c69284d50fb152d61038d25090652ae2e58d20a93b033c0148d1303d2527468d94851a4a081c6858e9d9d3a343aa4ec2091a4a521624193ed1a4140de0868d0e863b07a410282010412342c8df831d1a493f06084901c845f08141008d0f1f82342a014c029045e31e2014c02901ea539ca4280291a1e041c0ff8d0d040a346c07280f500f21a2c34986f70e223ea4160821d044e34546888e5b04ba40dc68b548581ea00fca4e502d8b560942014c22f1a1e342c63c810702f640b4113822d1a22345401f80790d161a4c35b87110052346ca428e5b296900a60f48201005246fc0b0422f81ea3ea4160822f2956345468f94f91a16135ca7d82090406346c686833106222882a7dc2c101ea3ea411780e5004652ac68f94f91a163e0404584d71a1e34942b98a690b0e3c2c2128592a9f3345410281ff040e346c68683311a4a0c442698a20a9ef0b8468b54b59a4e52d468b468181ca03d40b994f518f23e8401186811f52344a340d4f518f2343c0be8d0b03fe34340b980e51f42014c02a82b70d02164a3fbc4d327a215543ce87568d03061c63c81730fee3474047841d084a347c691810f0d0153d60c38d0ea9e705ec68754b581ca03d42d390f105c6095ca5a5485a9e631e40838d1b03d203d40338fe51a2200fc9f28fa9058201e42d8821d1a2a1a2c3478d1f056a530437b84851a4a080ca428d0c9f833f0468654f381ea345c8a4cc791a360dcc15881071f02344401f902104ea345477682571a3e16642e591491a4153c616080971a2953be14782e0a603042c35245af89ae342a014c22d1a2a089c688802f005253bc2d885af2602347aa77c03728f2135c68f54ed8b6251e2a6dc2ad1a2e16bca6d54b7a96e16649f254eb840a05c2a5bc0cd29d6345c7f294b71a2153ae15694e985823452a73c1731f5200cc0b654e588f60e5421a54e3801e057aa70c41b28563c22a6ec2ff1f0e1bd43ad84d71cf1524e20d8d2282cb524c25c401183f201a417f80110eaa3f3c377801504990046007801102c9535e151827513b14516a6b82188b5f169c69380e901ca039c07085af18f2046ca648f6fa946348a2d7c5b11a3e169c69380fd007e0ff403e868b0dee16bc8db8d168b5f047469185af08fa16c468f45af9a1e047469180fd01d2039401f8599012e537468f83f7228a528434886df1ede036415a8d1b0b5e5254685817b09b2349433290930ad60dc42b78218a92b05c460ac13318293dbe0338f6f292a1d72a6ec11d1a4600fc2d58d27081e52842cc868b1f465374a6fc5b11a25537611082b30491536e08e8d2329ba03f408c8c79023a348c68794db1a26039ca708d1f29be0942a70cd0f023231e40bd81ed00ce047469180fd07ee44dc26c94231a4a1a3ca6090cd1a35537e01b80e907cd537623d847d1a424fb468f54db812e05ec0f682b31ede4aac23f8d191a363494a6cc37d2125535e0b9817b29ab05ac68554d389b252baa68cd0f18f2533e0c38080a99b082433285cb28ca15b2a65c11b1a46046468b841d29753cce3b8876d0d763ccaa64c06f023203eaa63c28f05bd53160e081b6a98707bc158875ca983025c15a8754a97f0e8478154bb8bca349a3b0c3f3021e0e5c036847b013252fc68b941129761d843aa81e903de07c40f681eb1a3634946858d0d08f610dc28692bf037e394c19b913aa97f525ca5f8173225a475c08c810f00da11ec04c857721ce1db43b9875d0dbe0aac7cacf95043152fea5f8d25225a475c68e8119021e11ec7d0802121ce1dc47e193cf202e342aa5fd12d23ae043c23d857509521dc47e194bd89a64f32a5dd4bb03da07ac6858d0d19763dd2a5dd41100da026423d810f0eba1db41cb8fc307a216649e6810f08f6439c26b91d71a16108c933946f0b92063407380e91e32177aa08c2ab055a0abc68a94111a25))))) (q (q (q (ReplayFast.packedGroup 6 0x343404a86cb03ea093c689806b006a04cc09a8fdb0d561d8c69290531a42143c21b83972009414e686860180d6172c3008d149fb73f6c6928485200b51e468f4fdb8bbe19843034f09804e00b400880fd049603ec2468d228d970aac0198fa90d953a2601a94ec9cf347d469046cb9a260acc68a82b71a363a241928e7900221b2c6928e9d8cca5334265856c8d97344c1598d150b96348415b8d1b1d120c94686830f055e345c008802d055639e4a648c791a1e037409080350a1e47d436386cb0d1e1d8c21b8009072e347c99683e90de93a2668982af1a2e004401682ab1cf20adc68d802701f60acc68a80331eae0b6c1b24e799a260adc68d82ab0022176c1b784931a42125c68f8397093234941598d15056e346c06e8121061e0c94686850f23ea1b2c3b18436863b019c23f824b0639375601b947899f7527c68d425d8d1a446c20c841f1a36347c68e82b70726375468a822319f6048415f8dd51a2a446c68d86910dbe1a2c37b80112212449c1b882731a1e3ffc12e818703de0c3c68694c50425375615c94fa9aff1d6c68e83e90aee092c6bf8d1f00da11f41c993cf24e20f4468584d30b3234942e590cd1a2a346c04b81ef06e6530c36c821902e64ff26bfc5e51a4e2f062d293ec918f092c24d8d211b6211ec25447d9892e004415f921529911e26164811920251cce08e801100de4854398c2bf1fb51bd60838681830e01ea126c599049a10067678d12849b093463c859908fa092c036801109320afc78890cd0ca2346c200904f01f6345404e82231faa3432200c2b700e2342c0fc82ff2516343c1b8817b06aa1cc439986bb29c6037a126c0111a1e48543b08d21092208be15f94c882cb046c24580151a3e343c037801102ca349c90a80fb045e345c086945f058e0b1468d8d131a2a07bc1b9859b063e1bc436f910d043108be037848b0236004411741658236122c037801102ca345c117d21521dd05967858fbd0236122c00a8d1f00de004468e83ed02ca348405080fb0596344416294d71a2907a695883ce82cb005468f8d1d07da5044687810d023602642408d19203a342c0f684d728ed00568678025002a349c78d8029804a1f7c68b94111a1e04341d08d2101320e6c68e80350022348c2388db108f615dc1ff84a9118e1db4a58875c802b433c1d08d21073634741c880151a4636c423d8d230802092c687857709521dc43a58bc11a223c54a514015a19e046ca154011802a31e400883e902ca348c072946f07fe347200ac01102ca103469140118052344c0b28d23002211fc69282091a36081c68582ff1a1e080c8df824b0aee05f4340905280230594691824b03d2312468780111a36081410082091a1646fc692857502fa13540b086c10eea1e243d084a90a1214148f485cf260e18449cd401182ca348c125822f0022343c0148d1300d607a415b80df0dbe005468582071a4a15d4340824d04311a0607280f506e20dcc1718d16849b081c3408d24802b00a4689806b02ca348c125801103d20adc3aa86ef05fe093400a817d1f6500460b28d23049600a4689809501aa34340ff82010406342c68d8d2509aa004218ec7550d1e53d4992424b821e343a117c5990496347c0b28d23045e31e4687831d082e34742bb824b1a3e4fb40b28d231a4236c41ca947f09510c761258d1f01ee0f92117c31d0052344c15b82451a36539ca7c822e863b16641258d1f01ee53d418e8d1d220e349c74e80030fb10c7602087d884970c7412543d387d64392125c1651a46092c6858d0f040e34942ba858707e6134c5f8431d82ca348c23e824b1a1607fc686809503d200a4689806b1a1e043c1028d1b056e037c3ce87551f86081c69280f701ea0fa426991e907aa19442cc85de8497343c26b81651a460fcc23e80291a2601ac0f48c49021e15dc0be831d0d821aec3ad87750f120f3c1ea84a90a12004c2e78755055e48620b2c16518f2343c1e986c10496342c18e8d1f0836375218ec17d0052344ca41831d2939092e1258d1702ca31e468c86f51afe349c0148d1301ca081487a818d1a3634447d082b7043e009474482488deb1bd41e9c75b1baa35fc693816518f200a468983e90836108468f8d1d0b3639e426984d722263492125cd7f1a4e059463c8d0f0052344c0f482af021a37541f4841b0842347c68e859b07261d6412584850dea34943ad82070b5e0f4a744c5990b363c2468f4dd582ca31e407286a70b2235fe0b28c791a1e00a46898dd51a2e0abc0868d7e9bab109407b80e501ea0b8488484bd20fa500a6bfc16518f210940728d7f02e6023a6bfc16518f210940148d13200a34947db8d7f012a003c68681ff0402342c68d8e8905fe3752802d0052227081c6855005840634341048d1b0052344c17f90051bab1af46ea4fb7890a53f468f4dd59a3600a4689816518f23ef46ea8d109aff059463c84250052344c03581e901be3ce46bf8d0b1f6e349410482031a3640146864d7f81ca35fa80ec18d011d3ede68780291a263a248df82011a3613547db4e8983d2444a0b2c0291a2601ac0f481651a4e521468d820504020824a738d0f1a1634348df8d25020e0254744901d1a3e53f468c911b07be345c68e82af00823eaaa7ec4832a12348280ed4851a36080468680951a1e041c1048d25040a342c8df94e70052) (ReplayFast.packedGroup 6 0x264a558d14834b005468f80191a1601a4365809503e6057c68984371a2e098c81b8599034a349426c84850d561d6c9f483d6834b093c68d802d086e345c2d480270022067400a8d1f006a008433281a509021a8469041a5849e346c332802d086e345c2d48027002240dc1bd80fb0032342c0f9809500d21b2c09086a30d8a0dbc18781a50a1a41aa127c4371a2e057c68980191a160bfc127443782be344c00c8d0b03e6025400a8d1f0d960484013802d00220afc784837b01f6532408e8c791a1e348c0bd847d1a3236447d98d2505fe536468d437b8032342c0f98095002a347c03486cb08f2124c24c848d0d5634846928d230eb60dea131c0191a1607cc04a80151a3e01a43658d17206e1afc355875b04c6124c24c848d1a423494691837b872e13641f983ce84c7345c81b80191a1607cc365809500d21afc35587a10d463ec40af8d13086e346417f8d1b0b52067401a8021004e00b400887351a4a1f5c68a860102be344c11180151a3e006468584d903e61b2c01a80110ca219742ab85550a1a143c690844304c60c3c1b2837b1a1e193c2ba845f1a451f5e00a8d1f0032342c008819d1a2e16a421b815f1a260bfc68d8d190e6a349426c903703e61b2c04a80690d7e1aac3d086a30d8a04843eb86510aae143ca5547d780220dbc2e5830f1cf11cd60168027006a0084332909306de0dec9a08e9d065d1afe00c8d0b02be344c21b82ff1a36345c2d4819d002a347c01a8021004e00b400884850902349469086650d43172c300c36f268232aa21bcd170b52057c68980151a3e0064685824f1a3610dc8318c790fae343a21bcd17049e346c81b80191a1607cc04a80151a3e1b2c0908fcf09b20d568668d24849f16a481b815f1a26006468581f3012a005468f80690d96009c01680110d421a8c3548f37049e1d7c39a84d91a2a349430080fb0b9634841cb84370a1a41ac328835506e6343a350c0151a3e00646858027005a004423c847d01f6348c08d8c79191a343a2d4d03702be344c00c8d0b03e6005468f86cb0242004407c82c9058a346c68a82ff0622414c12781a5090a143469285dd0ad90f7681c8d2086a71994835424f8032342c04a806906220d4c687415f858e093a00ac0191a1643d435f8d13006a00b400c8d0b02be0bfc68d86cb0b52166400a83dd18f235fc0088d191d12345c1be87dd1a46092c3758d15235e343404a8fbf0d42087c1f48d1125123cf2744c3dd18f200542d485990d9600d481b84971e7a0fa47c886a09aff0af41618d171a2a40dc37546bf8b6216a21eec15f0032342c01983dd0d7e346a1eecd7f0b52009c016801107ba532c8424d7f806a0084a5348c781d23cf200ac8c7002a346a463c15f0032342c01986bf85fe41b468940158d7e31e423c8027005a004484294cb02360054691847f1a491afe00c8d0b29e61afc0678479006a3f6a35fc07708f2057c00c8d0b0d163e8c4638d2308fe34947448d1305fe1afc68d8d1929b2047a463c03508f2048406d80191a161a2c35b81611e7a01dc008841909aa349446384b30ad6064c3f9890f09ba139c4a548c78d163e8c23c85a929be1afe2d4859902be0064685802700220bfc18f8d1b238634522d4c03507ce006468586cb024211e424a848f091234946908d2303f6026412585a91f6a43bc68545a98032342c24a94fe82bf006468586cb0242057c23c8495091e12246928d211a4607ec04c824b09aa3f3a0afc0351e7a00641f4815f1e721a444638c790b52344c35f8d1723a240dc04046bf80660aec8e345a9918e31e40af8f390d221afc7c583e90d96444c8868d17019e16a2463c15f0d821dd41f4841b082e343c6918d1d0aee231c6bf87d91a2d44361f486cb221a01f2889d3bb221b001c123415f8032342c0af90f583da343a0afc0191a1604840af90ef82fa343a2d4c2bf0032342c3658121006a009c016801101f61f74a6480fd1a4631e4687817b03da057c7d98f39012a000c3488d0d00f604dc09c83e9081e16a469350538d8e1bbc111900585fe091a00cc03520a64014010801901ce0afc68b82c71a2604c468682c91a360b1468a8311044640dc3658d1921de31e487a8173291a020434586f704c543d6008816ea1df06347d0505380320b1c68982c51a2a0b2468d81311a1a16648294fdb81020fa479e4763a1ea34323accd210b324fb200cd0ef0ec6177c0088131026604d400c8d1b1fb634842cc911f0eb2347a7edc5cb1fb6181a3acc02d004e00443b180fb01fa006468d824f1a2604c468686cb09021d6487ac1eb1a1d1d66a478758a1df006468d8135026630e27edc66319551d8e78487629e7f446c68c4763a91611e41278d1300d604c468680950d961d8a300c479092e12642498d1f1a4a18046904019849e344c03581311a1a025436581f51e12006423c8763892e126424986ab1a3e349469087630c03143c79f40199e1204c468681f5049e344c04a813502661b2c00886010b32447c68f90531a2a3f6c2e58d251a4212142878018a0a71b2c1118311063e1bb47d882629fb7172c2ea860728ca43ba300cf09026234341278d13026a04cc01a8fdb20a618046905053806a414ca3c8d1f1e1204c468680950d9607d41278d1300d604cc09a8fdb0d561d8c1cb8011086e143430390ef8cc215b2829cf090262)) (q (ReplayFast.packedGroup 6 0x343c083849909260c746928d211f8602648f883dda966346a18ec02918f2037424983dd1a450b66822864d05823f94153428fa0be20ec68c424d87a20372031c3f7294100c682f90f107ea344c2cc83d11a4e004416c80dd1a4600c41268d1f00ea018c68a809705660a3c69284951be603ea147c4151a3a00a463c8dc10639018e1e88d27082a01d4014801500220a3c827806307b2375479a424d80620fa41e883f51a260374691824b04e6349c0148c7908fa093469286011a2a172c1478d211a2200fc03e868b0ea252f2300cd25049600a463c8067012e0acc11194b31a3607f47eb403187a20fd468982d901ba348c13985991a4e00a463c85c90062347c1fb824d0aae344414794b325ae3c442d4c4930b99155e10f803f294208ec200c6e90d2500c62cc8011092e01d407d803107c10fd62cc8ece87a30f442cc840107a24854008859b1a3e0fbe15f909887a334641e883ef01e2404a1f7c02918f201cc68980712786342c00a80111a3607e412792aa87af0ff433b43d1a42a00a463c8011005a0afc69180fb0926348424b8d1f20721d6c34a840f04965344014c3f50b3216a401483d11a2d00a62d483f50b320f5c68f80291a4e485403780150022155c691848d1e1603ec68e82c7058a0b241f78d131a2a346ca6e94ae8aaf00a4a5d43f58052349c2ab83d71a3e00a469386011a26166c90a8d0f00de005400883d11a2e1794691848d1e1603ec68e82c505920fbc68a8d1b06e628e4a6e83851a1606340b543d187ae347c0148d27242a343c0378011005a0afc11782e31a4603ec6908371049611f41fa8499072e34941e881f10aea1d5c7e186df0ee20864254817323ae01547d046018052349c90a806f00220b1c12985a901f6123469194ad0bca53da2d4c0291a4e155e08c811b1edd0f5e0148d270fb2345c1eb811b29210f5e3ec8d17092e00a469392151a1e01bc00880fb05560b1c16282c91a26345468d822307ae166412486ef0e1a396c68885e529261a9a1ebc7d91a2e00a46939491023653820f4c2b929dd00a62ab81e91a3e10740148ca883d316a468b94110aae348c1258d0f07ae342c009c47d03da05f41f984d703d2004ca3b41e982fa0fcc0f445af883a16ac8da83e48b5348542ab8d231a1e00443ec822f1a3e1d8469045578b6a0372117c493045d0f5e00a8011197605aa0f4c1ed09ae07a213ccd1f1a260abc036824b08f200540088493093234846928099072e0fcc13c437b8926348424c8d2507e60e5c04c806d049611e400a8011045a345415682799b821d547e194d3079d09766ea902c83bf12549ea41a5a06e0054008868f04b9059668581f90de503761bd8d270b4a347c2cc81df023631e40b28d17091a09e468982af1a1e40dc24d8c471892061c0d280811d2a1a4c06e871107ae34941b883732126346a1bdc1df023631e40b28d171a4e123468c80e71a1e40dc24d8c471892177c32881a5030e0204349871106f6106420f8d1f1a3a540c68d90cd1a4a03740f885730fed0dee52485c9120a0c1c0c98a2d13e2056c503837305d20be4310902a84f3039c5ea41df9a4e34640b28d1706f631e46879037091a126c0c381a501021a4c388827903be10de2468011242a03ea1ebd50105ad09e66238c4905920b1468d8d150e1609e490d40e383de038a1bdcf1b084a3c4c012901d1a3a32a46858d1f07da098e26b8a4284bb0204127c17302d647420d2c40707f6347468f85a5220d05de1cd8b7e82cb349c246811d057e05dc0d281651a3220ec88441a58b4e344c3998c790b320fa420f8d1d0082346488d8d0f1a36041c37a82b70d1609747d193f71a2105de15f811d1a4e12340088f1124a6344c68c91091912446c6878d1b05c207bc15b8f4302ca0fa4212841f18f234740838187008201ec12e82a7209e01c43794165897214dc25e415f83e247ca071c373043103762428d1f08323eda032c0191a4a343c63c817b02b6064c2b9890e805b047439840199a1e31e40bd8019005a345c1eb80751a3e120469080cf01ba01cc6898d1901c611e417f910b1a2205dc43a8f0d08be12ea00cd2150022006415f9064805b05ec06780db002a00440398d13191a019468d808121261a441b886df228a15bc01640199a1e31e468b815f1a26059468d837318f200640bd80cf01ba45247c08d271a22169c8108257297105966878c7902be344c23c8011003219942b58d0f18f205ec0ad80111dd6064c86685b11a3e0feca00415f82f6033c06d80dd002a00446468d1b21260dc4016856f228a433436f859923fd00b633284790ad5006616382c91a26323468d4015802200b401380350032342c00a8d1f034a343409b813902be11e4242848108fa34946908d230a4a110c303866111da343c25584af058e0afc164817d1a26345c68d8165191a31e20afcd0f02be093c1bd8d25086e155c00c8d0b0d9604840f6826282bf057c81b82bf1a2d057e2ab815f1a26006468586cb02420b241628d1b1a2a07e417f90588aaf005468f80190b5d10de013802d002203f412580fb0916348a1bdc37b02be344a1ebcf3f1a350dee1278d0f06f6345c15f8f090032342c0fd80151a3e136436581211f6a3f3c0bd93f905fe31e43c48d1a86f7006468581fb002a347c26c86cb024240dc687824f04c705f47da424f812e) (q (ReplayFast.packedGroup 6 0xd0c1a78bb88df304341b983110df11c36203870ba78e3f4c37a46f3830642fc7c790ac8d5f049435746ef89064722375c0f723f11ba60f1805703c1079602e805903c91b2e19a826b28c200ac96d46bf825606e2354c05725c91a9602b80c28d4344741f1467b92ae2d0233bc5cd054e124c93546018ab62d522f4c2c504e116c61928df88b57014c04645a984d60cd41534567894a179a2aac5cf257114063068efe88b30cf40f04437a70617a2201c6150c2630b21fac035004a053a1eecad3094a2aea1e8c7fb07a213ec2808c1687a31fec1e88c3087af12bc78e43d18ff613d460c437d8c9a0e221aac35512b2252c26e895286f7080c9be435586aa4e244a4435589e6497218ec67306760e220bfcd8902fd0c0e2e9845885b3174c05392ee85771c742e88646851f09bc9b1425d860613543d94251824e406a127c14b23510936104856a849709ac2e64247887a1732116c0c1022e3d52113c1170181077e320860b1de9059623f81fd0eb9037647c892506960d3c493406586760e2a018c10f220900a602d8f60802b16a42ef401180ca344c1268d0b002200c400a8fe51a22536ca74401580ca344c0148c79002200c468b811f055a005468a8d1f01ba52dca5540659a3209340148011056e346c1578d1706fa00660c98308802b00441568d15055e3bb46894011802200a40b28031023e006469080151a3e09346858f2f0966019200cc24d1a1600a4241801882cb004406d824d1a1600c407e802918f204746918d0f08fe05940bd8d251a263464a6c92ab1a35059600a8d1f08fe34942d881de802b0934685802908fa121400c8d2280230934685802918f253cc1268d0b21ea091c0b28d13002200c407e802918f2019c1138faa802300c400a8011012e026404a8d151a423434116832523ca46b4773852116f905961268d0b005231e4a79824d1a1600c407e802918f2019c6238c4902ca345c127837104961a2c34886930dbe1c4468782d703da3f442e8875d012a4642125c03101fa00a463c80790496000c128424f848e0934685824f21ea09460b28d17049a342c01880fd01d200a463c80670eba1d547d58b830d161bbc003808104920fa41e4859907ca347a0b2c2471a320df4127824d1a1600c468781ed023a348c07e802918f2019c3ae868b02c9093e04b80952931091e1268d0b006203f40148c791a3607e4687817b048e4aac6894247805231e41238227807e3444113803101ce3ea2123c24d1a16346c0fc802918f2019c01880fd048e0054008824f1f55091e1268d0b1a3653c468982ff106906962ba855482cb1034a67407389ce13cc5df40318062091c68f8075049a342c0fc81f303f6346c6868d25013a438a018c2511a4605941238d1f006201cc68982af005231e481b81a51a3a010420186a51f2202643ac41a584ba345404f8165048e347c03a803100e6344c157802918f240dc0338011073606943aa80991a42123c834427987d23cba0d2c2471a3e069479e8247092e347a12ec2511a4605941238d1f006201cc68982af005231e481b8067012e1bac3aa85990d1e097468e839b07c606960148c7900620fa40d2425d8082100ca50425182ca091c68f8075006201cc68982af005231e481b80670022122406e921501f60b1468a809704a21d54375868f0b3244fc2b38d1c84a3091c68f80750912004490a80fb059233ea0b2c2511a4a00c40398d13055e40dc0148c79049a059468d82471a3e01d490a90e284a300c40398d13055e40dc0148c79049a059468d82471a3e01d4008847f0906348c69082c91f71093600a801102e1091e123824ba92e343a123c015002205c41238d23006201cc68982af005231e481b8d0b0496166406e83d7090a0062125cd0b048e348c01880731a2600a463c80dd0b360ff442e8e950cf6006600c8d24848f0f0c01880731a260abc0148c79206e004413c83f708fa19dc2cc824b1a2a027c16280fb00e2342c12687f100ce1d743aa86a5216a1a2c377800701020574123424d83f2094468d424b80e6344c0148c7900620abc23e903707ee19dc2cc83c304f2092c68d82c9049a09446859103013a1d8a128c1fb06a909360398d130446025c23e802918f20fdc01882af206e019c00a80110eba1d5485a868b0dde0204123817302ba5352125c0731a26088c04b847d005231e41fb8031055e40dc03380150022527c3ae87550d161bbc040824702e60bfca6a4073858e092c6918073086d092e01882cb0496528c693424b8b4e092c68f8031002209441bd9252849716ac12e40319a2e0f44693828f0062344c2d58ece8063345c1478075002200c424b904e80630934691824b1a2e0a3c03a803107a2349c0148c7900ce004468a809705660c7c7c582bf057603ec23c84950d523494a4592611a150aee2d2885e849b093468b428f87a203741478d1f00620044691831d1a420aec68a809f209e413468983f500e2342c0148c7921ea3ddc15b83dc8577347c018802918f2348c18e8d2120be0aec68982b305b23ddca458d0a85770a3c0088073057648ba18ecd23063a417a1fac0112516413a18ec28f002202848268d131a3e00c415f80fb00e2342ca5a82d988fa00a463c824b00ce34641be8d1b19f60bfca6086ef1c950a3e68f80f9051e0b8c23c803107a200a463c82d91a26) (ReplayFast.packedGroup 6 0x1f1c38a8777084e0e9c1dd884b108a173c79f8cb9027603ba822c07500de18bc2da842aa08319cc19d838ea06f19043fb502d824e37727c9c47d079d3b1628684429bbb14340d140f181e2213e3fc884b09c6213a66fc34322a23b7a65cc1431da103c6078884090cb3b146ee485385d232e2078c01d1066201c038806f061620b4174929927424e049c9819301e2211409d88650b9e15647b4864110a5009e7c98be2803b01c40378027003a03ce0ab819281e303cc07886510bbd201e403884a901707c410a4807a542202c9a684e1100d202e66f92a100e201bc0cc880aa05701c40378027003a055465050218c4e18e266fc8411e3240842e280f101e6177a63fcc7f19bd40867a59298a03b18147db901b84de0cba809c05f26c94016135832d041240d43274ff38c0e0c9ca0c489d8c2a185c44e4fed8c26185c5094fe98b9a0b14a0c45fd8bee0be42fc85fd2305164e2e385929fcb01440454fe39fc6071c0e28d8e9fc700440e18d469fb714c42664fd79ac2072471c4fd1882e3dfa463c39b082e231a71ec6430b9e48fa0fcc1ed03f238f269ec093013234f2056c47b089212a47f980ac87a30b4c4ad435587a20d52762c4d509ae3b127e7c4cf0e690ec6267804b07613efe3038fb78996132401c4fb389c213cc5344a3b913228ea7d6c9e705a628ea7d4c5d9124d3e8633585829f2335dca3e85949bdf11b48a64dc38926092a5d8c63f0c862ec26dec2230566097a6ddccd7249a3d92656c65b0ad53266a1d8cad03da32620fac1f503e607b40fc8dee83eb36ec0f581f51b8536ee6de8dba9f1f0cd413582a49bcf18340a285809a4b07e417f8de71a493e2e04f907e9eef025482049b389aa2f8a4d5c201064651d2387c70f136626aa7b8c5430a822fd25b9c35b06660ca20a5c14b03b9248e7b88b731246138448f4b7389c613ec5b94f71923a2d842778b689edf4d841b34f3b9e762f8a7b2c03d020e060403c4f55812e0ab43aa4f3f8bee0be2561c7f115853cde5088a1509e6282a6a9c0970126354a79ad04b23c5376e26984d51bb522f623988bd08dd3c5e19e89729e13124c9344ef58b9e1f52776c59107761722767c5c90b1d2ba6320864315d13b2e10181ba9d3b3d948b8429985320a7c2ca91890b9932e630b8cb89d2b182495b4b8f96522e3a744c5c30b2139e635b936c984b124c22143138c2e0d0c177920d05f232e438987150e3e1c9439d8c2506ee05f42db8312991705f46454e5b81360a8a1b5c2c906d5392e1bb8fed1fc535fe5b68cb8965b48849b14ad7883251b2289c19f098a144a4d2cd7f0db9144e28993fe93272b5c4c981451659268e4d1814516d51c3e4d989a485af043416b870f043135fe35d8be2936735fc72589b29ca73d4ca3e4e4b869e26526f9c0ff220101f61f4807c9bab046ca524dc1868e18fc3ea8fad0e4a17d48634d91820202b26c4c34327fd35fe1a38343134532be1078cae9a93182c30689f49a87083c0a292bc8d7b49fc36842b5856e0ad472e431f838632ba189d3ff06262f8c35e831e9a7704cca754d37869e195a699c34f0f652f9e0f58be69a4f17449af476183d61d82386c0410e19349615b90048027043c0094d2382fa520a690c61b25fd040e081940c9a3f0cd469b4d1d812e50da68dc1090101346624092a49a2f111ca724239823a08e268ac6732341344e259858687a711f41e9422f814208ba688c11d21e5343e07f94049a1b00ec9464d0b890e465a67fc17927a533ee26993d099af070c9e44cbb8cde4aa2646c09327f506fe0ff81be9913045ca24436186c24aea63cc06f264131260919054988f0cdc8c64c2d8ba2485a2fbc60b0bed24fe298930c8a07140c49f4bfb8a6e48aa5fbcbef17f615145fb43df9e5e0f7c2394c198b9a125c8344b218c121834590437b8a4a0dea60bc05d1ee12f9e0808cd697c707cca0f4bd58906111c2ba8d0927463d225dfc53708dd2ee613b9420904f121c4134b838402470a5bfc17d21652df65be83fb07e60fb467c4b7d96fa101c1ff8cfe96fb3b2c2068cf48fa307543e84b418e460c024a5c5451295256631385b320de16424aac42d214a10aa4a9cf17091603942b5494b841e350a2b3c5cf0acd0c7633985390676468c18e49498a6e42224a3c5d125711bb62e8867e8dcb171479042ed8b123c2c0c94239891a12f209ec21f00d609fc02280930dda34cc34c86e50cf241d4465823905da173c09e8f68927b029c778828c9277306c27d8954924f1734492c2c50bbd23e63da85e68a0723e4275850291f323e427784fb17c523e649c84e1127521d64a3893d17ce25242768c1690bf025c7eb47aba8c644722d0d1e30f56168241dc26f046505ee7158dcb02f63342188ce5d0622398a3fdc6170fef18247f447f193ba13744ef46898c7e1a223c4c047075a4fd40554785868e195a1b7c2c9041219943c287890cca082416484990ada06bc1b747d988fa44da3ebc1ed04291e260f1941b254d1e1629a85391ca51e060c190be8ec7060c856476183024f5a116c2470b2a47bc02c82970459169e2d393e4862b1c9c3c6938f062906f60db81bd040614a23acd11d1e791be66a48d591a76358c6a286f91aa514163399250819f14143c087850ea21b741e780db019e085239ac4850ae6134c1e794530a091cce85386668e63)))) (q (q (ReplayFast.packedGroup 6 0x3e496c4b75975a2f5c1a18b7a9683039c07485de8cf719ec5ba49578c3a19545a087e88cf719ec1a789571709341e31f9028984718fc3208c228d13173c34443d987420f644934cfda8ba0a825d2c92f09ee2cd65d28933966a24ca5f0ced917c12f0e5628edb178523e630c88f899f310ec2e64cb7891612e261dc0a71875310e67e8411080a102c67c47098e12310c65b43f1990631f41f88d390022341c0e28d809b1736c4a438daa9a0f362c1f88d8c99fb33f420383ff1a0d33f667e840d1da52ff625384a314a92f865f084a517f9485e52592b91499408690b8cd099ab19c48104cd399aa0fb4669522f9d763ab42278d60a45716547b085cca433123425c51eb804a0f8a200c40123d5485e73383f71cd548362788a6084f7393c6a6827b1cb93dc67528dd705fe39b25fbd1e507112fc65f88bf71ee22ffa8afc03d00760042665c107043132de3848cb68feb1fd46654b6b9416057452d431fa2be0c7c7ef4b57a5722dac27b8b56a41717443fd51ff869e478a075c09f013603aa8fcc531211147d68998cd0961b13ac5594381870213dc2758b0ca3e744cc89682a8a3e341042ca48fd91f6138447e51bf816603ea87dc10f20e9312607f8c48a1cf51ac8df50658cd641925dcc0ff1771069623f81a49987043c6614b95821e2e523ecc1070fb101c61008070a09f14e49f84d3d812a34f212ec61b04b90a1630682849f57019c7d54f3380d23cca1b0c0f506c1312602390fa8f3307dc3cc4959807a3122357c5c112b10a3e04f828e830b06143574ec9821a530a018c1f1006106960f881a4836b51ac0da45ff8c1a17fa661c47d21cd2e560f89438938b02649ec49c38c8648fa133ccc304cd24ae764904e9253128c77044fb938a13cc4e144ef89de138427d892a89df24a42778b94908b211460dc4eb09ee306a8f7c62f23d31f343438d269ffb0b4c7fe505d84124172172c29d05c947960cc91c329d5475e9ba89dca3a314c428249718b6e25c2629c14518a651a28e4c6730b11471e3398bfa963313cc58c51c3833604a40cc50d5840240d249bc207040a199a0d9c1b3126e14b430290d4926f06cc297492d925a24da5bbcb7709e62d9a8dfc33720964e42617cb8b185d441688282a0a3770ba4a3449b98b6e26e28dac5b716a5468e0cf8318a0a31f5477291bb069615cc828501d840640728d0c6110ca9465e5f9913aa32325141e0518d828a00428c1cb8b0ca945462758a5aa29335044e951458c2a184c58d513f8772163a89bc5cd0bb6110a894c3bb12920a7c1eb405d80b201740f345b38b660e6c9974ab98ba2173c55c4f598a7219cc7ac51139f6e14a2886c4e114d542d601b90b4a21716dc4fe50b5806a42d26ffc0e701f212ea59cc5bd1bfd161659c89e88ab714c42ad8584a20f051488350b5a42a16d4820858e9f673ecc85a4b9d8c862e725cccb9509ce2e62884c41720de16ca4e2d2dd1389441e4bd85d313690dae100836aa20b4bb41525101a04a164287ac5310c9d43ce0ca819900a24b4a877c1950332053404550e9867649ca871c0e526a542d652d84e714bd25361cd932c927724ec27084ef129942ce8818198a14f333c146493d8ba624f284cc66b20ca3bac2c450858b9e50fa7bdc63f1ef541fe2f0932aa0eb05d499c5073898a1df47ef506d8a6e16225f8cbf70a8615245f84d15867a2e3e05f853b03c52e060cf87d50e4a1f0a59dc53728050c76905831d1a292ca62eb85d901f51cc65948b3b16521cc45c04b29971e0d0c5948b56a0d324142748a42a0cb157c2c141cb8396145a39ec73d04352bee19e8afaa0c741cc150505f9eea07823acd4630eb1415682a8a40a0b34ddc99b505594961384521501da25e06e41798606818f0454063401d803a40727c5c01d1f153efe00e8fbe9f6f00747db4c17803a305a7b7c01d1edd306600e8c18965b00745964b83803a2e0a18ec01d06390a3e00e828e9f7300747dc4029803a00a2829c01d27bd00b600e802c84cf007413341b5803a06d26f8c01d1be1413e00e92fca09b00749b5435d803a0d72623c01d188d3d8600e8f60978b00745e244ab803a12aa825c01d2681411600e9342a0830074922502b803a413a802c01d23853cfe00e90e29def007487440fb803a03ea775c01d1dd500e600e8038997319ac2c44c918b6a486a60ad1290a592fd61ba82590596491a5f7c3431a812bee05f82a6913b028c0ee41cd833e029c0e648618bb60e9242bc50f17dd213e19a90048193032492080590b29212e15f900a85130a2431f8a4c908b2fd42708bec908312642b54289851203c4419ca47148220b626e8a42900f0cdc94247f9803a3edc9f0803881e314c4078414f85e6053a1c1c5310b050e0657d84e115f10c6e16989d88513190452240f18ab23e82077c259051101d63208ef680e30c940dd406f982a05aa00ec01d01e2201c183884e803b01bc00e929280df00743fc8c91061a0076430806f01e24d341c18381003a32e442b85390c9d01be0778071113a218403a806f06364954420882d106610a425782e9108a173c1d3882d02763cfc4254cb989e6212a44ec30d20561fe2038c5b500e201bc65c819310c220b409d8833113a4b0265cccb9253203c418690409973218400e884b09f61fe2077c82d10662184420807500e201bc30b82e9208a) (ReplayFast.packedGroup 6 0xe9c90f8559026a282c4af814509e617dc2e78b5c826b15640da85910532170c2ca83a7026a487c50587310672239487a8777028a267c4cb861305211dde2fb85cf16b641cc59547318cee51642fbce950bee4c7233bc5d10b9e2a4a2acc1b513d515560a2877d276106d62aa921f0b2a164414c85c30ab206d447286770e622dda33bd21f0c2e18bc3e387150b9e293c9d884f3137d06d630b921f0c5e15643e387150cee155490f86170c5e1f1c38a85910532170c09a8b77257206d49d884fa836b19042ca83b7077a2974532873106662a8c1ad81b48e63190c5c345598aaa487c30b862f0f8e1654304855911ca18ac58c87308ab3155490f86170c5e1f1c3b38595074e24a458c8a8716222c0c4c484a51989155690f86170c5e1f1c38a859505320ef409a85550ab20ce44728cfd21ea09643bb87e327620a462e7862f0f9218243fb908505211f8e2e7862f0f9218243fb908516e91dde3e387270e2a1ddc9d889bc8eef300c5c892d5137515662aa921f0c2e18bc3e387150b22165414c841f026a19dc30b862f0f8e1c543fb92b90c8215649d8896d0a6247222acca6514ba14c42ac917a8cef2ac42e885cf12f9155690f86170c5e1f1c393859505320ef409a86090aaa0ce44728cfd21ea096457486770f4d1cc69098ae48cef173c4c38ae31a962c122aac135243e24a42aa87f7257219043218b2323a22bb22aac929243e18bc3e383818c121e9c0788641161d0a661c082990c5a254214cc5550b2a18b42c885c90baa0e0409a921f0cee0ce447290f517520a642e78b5909ee2d2a33bcaa916ad155631685910b9217541c0921f15b2155456f438187022022315c5cf13e50e0690f862d0b2217242ca8135070218ac19c88e521ea19dc2ea82591752185c31787c70fee1c9c38a85cf0e624ec427b89b48e63302497d8b908c57487c30b862d0b22172455487f725720a2427b85d514c916162e785d1156d140e58b819f131513063218a2a85334ae44d18e948523190c4d341358b22169c316830b0b2a04d41dc8585252a0eec90a8777053213ac1b385030e620a448f98fc5238600e214cc43d048e09a401c8fb7229e04dc7df8baf0c550a4672a8e63043e16541dd84450b220a646ae85c90b3213041488dbf1d151dde1dd877689df10f4299824b124e126407b8c1489d70cd4135867685af0ac41b982d6826b04d42ca858511ca0d9c1398591243e18b418585a709d6105420f8423125e2e92275c62d061613ac72987e10a0621143f1853f274e066a260ce6304e61f2c73d41358c5a04d40cbc0f1251504d6316928b243e18b42c288031d123fb431787c70f1a165490a923104d2410413285910b4e0c2c211841f082a239413985870a7e157c3308365025e2e9409a86070266065c49a8923068613ba09ac4c1026a32840cb88fd129e4cfc2774a858c9a0aa2472c8e500b616a2401c5910c5a1dde2ea85c88b0b16542c8921f0c5a200c2e18a850baa16141dc83bf0b461ddc497836910891dde90a904b15463efa2c2c8030b2217542e18595074e487c92e87770be61612542c8030b22170c90f8aa5150a2af427b89dd2416282a55ec9d9128e2932556c5d113b92a962ea880295470bc49544a91a87e29da3bbc62d0c5e1f1c38a877715224ae460d92168b0b4ae42c24a91956224a427b91071da124a64f985d313a5200e2ca921f155a24a41dd8aa5262e200c3fb8a85984613dc1444803a62e18bc3e28ee50f8e1c542e8880309ee25ee4bd8a9127622a12494caad262e487c55e862f0f9a1f143438ee5125213dc1448aa30fed2ab62ca921f15920eec31687e10cd614dc7f68bb70c5e1f343438ed715592b263168abd15921f8255ec5952482164490f862d07d2107c211830b0b4e0b7c92e8fed0fee31b46328c4b18d2310455e8c74961b4dcc4f04ac9a43e03c45548fed206e4eb2554c5d10b9e2c345544aa58a6622f621e89271682123445e4803952a2a94562880315912a8e2e78aa292532ac495c8928957b09fc2ab4ab98b2a4d447a985dd205209c49154aa39572174455e8aa310062a4a5d2cce71cc63a8c72a87f50aad1cc65d28730978f1f3c3a187c70e4e285c5158bcb147924a65e38ac9181224a45f652a98b22169c41d50f58ce643d22c2ca170b0a1fea953cb8b0fc513ae33d84eb0e613f1613486769f0f48549504dbd9f0e3f146de52a592e6295c05389e697572eac5cd84dd17454a862ee85db01f50b9602c82e4956317442e78ab096ef2ddc3fb529984b24a4e21785cca51b10f4299865b0a593bb6776859487a30f444b1528b9f6629ec944ca6d09ba298a93fc171032549ce4e789c709ba2732938c5b50b1d49862e885cf157549762e885cf13b549562e8936e895712ac7925253a5ea11d2926d30b09a149169d58954a47f17342ee91dca46344dc1ce85cc9a7334e4a148010a3471aa42c448cf8c9a233a814c02500463b6e2ee85db04e23b1a76cc1bb0402080c3334063807e018a6a5c2ef23452e868218d4a973312644934b87973213842798ba096ef184c30b8b7696eb190c5cb420d96ea08345c34ed3877200e21b6c32906da36ae1948201065d24be59a867b09c224ba6c0cbcd255d2f5e20383ed19e12eb65d68ec107e63afa5d6c3ed07fe3b0a295d2311f6e14aa5c2c1af0a6a1324220852e96f7)) (q (ReplayFast.packedGroup 6 0x7148e28dfc8e2309dc130c5cb1cb9040e79786930e221a3434c868b0dee046c6688e2b022e353408e8e5f01ca12cc2e58e5d055a2ee413b8103038207141308371041637f418791c3036d16b608d8cd1022e35347348a4b1cce16b4209929d1cc916b67348a4b0b5a399a525c68b0ea2046c6688067022e35340498e2b023a397c24093cd280e3b2426985991cc6433473645ad9cd21a4436f868d0d323d8408d8cd11c56045c6a6811d1cbe16b42b78ccb05a644f4a048e648b5b47846118a430b5a18ec52384e714953d8608d8bf599a238ac0728bf49e83343c5fac17317e939de0f68dcb0236039473b4bdb82e62f6c0bd4f25a366372a769ce2b19a22fd60bd818117b73f246ca4b8f8cd249923e8c43d1732249c296848d0fa2193a57dcf7d1ed613324dec9bd0b212ae6310834b251d26f621e89bc909f06bc135884e8eef0d0c5fa473f969648842e3935088770cf415482a101722ae2123c3750e7e17aa116d2e1045a091c13783bf0eed04fe4b489f5027e2422127c53b017e0cf490a824f252a485419e91a9171e04ac21d8afb0b2a09a4769443ba42a163421d8cb8849f16441278bda9dd34c243898f630e4a454c94c91589dc70afc882484f909e43624ddc60d0c86173c77a86470e4a26ea5fad1a902763f7c38987150e4a1cec5fa90ca862b150c0cf83148bfb182c2fe49bb8e3a26ea76bc2592526145a768c63f26213a8e08390b09d2b48545944c4b98962682226c4d30899396e75d91db1d7202b46b0444d87da33ec3ab87870a11096e29293e2846f1a742268483013204048a080df042608dc12d82d11de50dbe6f4836e9cab1b6c36281270346383e28685629bef143c3cc4ddb838a35826ead031071536168b1916493170cec3368ef891cb189c99948d18c8e4c0c3fb45d9a52a0cd4135824b19f224ac825945b13161762275c02b04d61654275824711c90c0630e830111a21eca6bac5c10c4e41bc9974d4b86b60ccc6a54d5da76a1e126a5c02b1245347e306921299fb35048d58ef295df5054782857e863f1d0c38e872f063d2b865708aee997308fc11e803889f713ec9394c9ba0960cc209ec21f027a513a647c42324cd05b60b7816d01ca43da3fcc7f924650c6631f83188e13310c88a870889df14cc27788bc95530cdc29a843d21fe06cc7868aa8937b173449a91dc92370cd44cb826b252a33e4495904b059245cc48d89bd1dc630e2645c6731ddd31f611a89c298eb17447798c73a4aa319611a921e8eb31d6479e4c4b828a2da22c0c60d0b01310602c91471e19308e2d291e098374ec45204c19a8d2290260ac47b088e3d22191c32323792cce35b875109b2121459988049813010403d9447020e38ba601d35d1e61117e22f864e978f35d45e381790306326a5e3cd751916323a5e2d11d28f12ede27184e914bd21966ed886497534b5c2af92a0974b09941534b9d93be0b4c5194b9181f240fa5c3cdd527e12e1697a84429703046c2c446a198862df431986a096ef31f45ae83f719052dd624685de96af192490349039cce121473642b380d60aca152d16d20020a9247fc8ff05a6240a159c2230566217a127d13f049e2d5a1f5cd3919060fac5aecfe31bee3f8c9048d8496af488401c823f0b212d2e11e8594964714cc8cf45a18c32168258cc6691df9116e3b4868708b609fc2f64b178ba2279a469cc7311a52c462478c18961f11045cc8aa295db05145314ae5958e05144c14ae389ba13c45214adf8c3629aa260c63f098118c67e4905e887710ec31847b58f6a349a56cc63f17392b2631f921a844f0164113437d8c920df20dac1b5157b138427b8a42957309a455144719e0211c255bc09f1cb52aa679285cd016a3e2a552c43b007126fe5528337137d2a9629d83370c9e06bc9464aa38a6a1e443bb4a938a76080410481e308ca14b221cc439091a52221edcf9707110f661ed83d8952340c41c249bf8a7610f487f81b3108126ee7ef9323275d16a64dd8c46817b0cd413585a9017a02dc67c809b209636ac95049bd84d60db24ddc26f1255268e33983331ddd267e3a29094932f10f4125498b84d645746e191b91789176613585d906d9261e31f864114ed20ee178883a84bb1c4c772871f04b925f631f867e92a30ba431f8f688a5714d4295455b8ce6156a4a7c63f20a124ee3218b808ff3108c88447778eee1fe249ac0f91f5109f613e86fa924709ac68f8fba91fb0ba41758a02908b0d6c199866d0715200e1258dc308851f8e135891b165200523bed46325e91dde04e80a10a591cc68358e0e8c030cf494245f79ec2444a056c105015915662ca84230b210ef60978f908633182494042998c82190c5984291877a0edc62341358f6e3ecc90f8291026a14e419e94671e8200ac30b862f0f8a3b9419e9183178d0a4614881350b22165418c946705320cdc55c4319a43e0a4430b862f0f92182492e92b915210a4607881351eb248542ca82910b2214e490f83190c96160c2c4853f083e4a9c4224319a43e185c09a8f590c5a18bc3e392150b2a0a4438a8319244a04ec1858539232e07842c3913b0a7e495c77492a712750c6690f86170c5e1f3c3a189ef13a627b47fe8a0085df0bbc18c42998a72107c65c42919eb214e419b81af170a47e48099045003a18047b741b5a2a2290209ac1b50b2a) (q (ReplayFast.packedGroup 6 0x9fc13b8e4f1cba08ac030904b04e1061e286818681c70074301860501ce09cc13b80e2830f342473440e39fe6397206fccd11ede407a031c577030e412437a401d81be334471581871ede407c0818e6b04c235343e98e6500b6037c6688e2b030e15dc08a8e5f00c603f434886df0bca39bc00e80e31cc5007607480e501c219941a9824d215e14c42c48baf0c9619cc84b852300391f4e06f8cd104c235347158187020639ac2bb80631ede0e9c0af8c090d2a1dd460a8e6907423cbc86d879b8b4a10b2355c47b1cd1098671580df19a200ec0318f6f020639ac2bb86f5030e1a3434886950d321b7c3ba8be71bfa1aac732879b088a1124130479b9ede040c73580fd01ca329405584a91b2a11ec6f946ab81be334401d8f6f0dea1a543ba868d0d32040c735857700c603942279027182a329473b45539ad236520b4ce690a1a11ec4cf8d0881bf040c73580df1cce046472f85e51cde107461140df822635340498e2b0232397c03181031cd603f42a98e6502d211142248e69073a505412d850d1bfa07140f580df19ae068c6ca8121024e372c0c4901681bf11f403685770d921b0c06f86d9059e085a0b4c1031cd611f471581131a9a018c7b780e519861dc43b78fc30ebe1a646528d9502d200241e784d71b9606247e44169822635347158ca51b2a03f407280ab02d20704340c1c50a1a16b635f8dfc8aa738ac0898d4d020639ac07e844f008e330c3b8876f1f861d2c34c93cf278202ac6e58d9503823732228cdfd04c3505c734416981fa039465280ab1a3239da0afce2b022633440818e6b1cce11f40368f6f01fa010489c807b0b321a2c3478745219a398c0f794c11a2e05a472e40718bca397a031c1031cd639b403185751c55018e73680711cce018c6a68e2b012601b40818e6b08fe3dbc07e81f102be00c43aa86a30eda03647d884a919a2112422781191cd2399472f85e50b5a39ba0afc1031cd611fc7b7815f19a2046472f82b1055a398c72e82610ee21dbc7e1875f0b9639a41cb8449279a1bbc21984d91bfa14346e58325037d09867b781031cd603f4254844902d3172c734415f83e2040c735847f1ede03f40748c6718d203643b8879b095211142248451089e39a473292690b96143415a8553273a154206cc0771ede03943478f4080c701c47338e6d01b239a40898cd1020639ac7368f6f02be018c732415f88fe010422390a080c739a41cb8e2b03e2045472f806d020639ac23f8f6f01fa018c72e8f551f86134c1e740639cd238ac08a8e5f022633440818e6b02be018c14b858d181d018e66880631c9d057e1cb809903e201b40818e6b08fe3dbc07e80e50d161a443a8815f1d921b7c81c83cf1cc6166426c82cf1682372c10c866302e601ba06cce2b03e2045472f806d020639ac23f80fd01b21a3c7aa826081b338ac0f881151cbe01b40818e6b08fe03f406c85cb1cba3d543408fc302d11a06715811319a23dbc00486f482d33dbc0818e6b022a397c23f80fd0952111471581f10226334407480e5079e1f4c26c85991b96172c5a08e5d0ca234743ce85530a1a509c22140d99c56044c668806d020639ac23f8f6f01fa1db4355811502d101c67368bc100e239a406c8d4d022a1a0472f40d99cda2f040388e6901b2334408c81699cbe0ab413040d981b23dbc07e8e2b02d236540c081c921a6343a0b4c0711cd2040c735847f1ede03f471581690d221a5436f87750952111478793ed223e149c9e381c51bf905a603b8f6f01ca05a46874071820639ac23f8f6f01ca05b43b8876f0d1e1d7c34c80711cbe045408c8d4d1c5633442248ca517b6343a0b4c1731f9205ea038cf6f020639ac15882ad1cc639740b48d4d00e2399468688c719a101c668490270a1a143c0e080711bf905a67b7811319a238ac68d8f6502e605ec0b48d9482db3dbc0818e6b01fa12a422484471a9a399408a816d1cbd2f060818e6b1cda00346a68113022a334472f8bc10bca1a047378e6902ee30547324bc199a2019c71581031cd611fc7b780fd0eda1aae3558f7702e605ec7ba8dfc8d57019c3b8876d0d1e00c4001807a8d03040c73585e5178239ba006c1031cd639b423f8f6f01fa024c0068dcb00d207ec3ae86ab0eda1e842548445089239a4787850d09aa1542006c00d1c5505b62f281771cdd003604981031cd639b423f86810e8a00c4006816d1cd2112421a416d80ce3344797808502d91a067b781031cd603f4345876d0952113c2248e651cd23cbc20b8cd100761a027b7c1031cd603a41f483ff07e6399485b8e669ec301a46e54e779b2a37ce6b48e68949707247ce936c8b5b172c72e858d236e393a081c117023635346688f611be6046c66881030537101c20883fb1cca39bc0bb8e66820738ac73b86910dbe1a3434c868b0d863d8408d8cd11c56045c6a6811d1cbe03f407381031b2a072414d914104262ee4727827306e639748ee82291cc60c3c8d690811bf9040e34686990d161d4408d8cd1022e3534715811d1cbe03f407285ad0206399c5258f6f083e399467d8e6d1ad22ee41304d69838207146fe812b1ad13dbe34686990d1e334403384291e0a172c72e8f551772240c0e285251bf9292e08e8e5f022e353408d8cd11ec21a3434c85ad02061a3c0338e2b01fa24148e185cb1cba3d545dc89030382) (ReplayFast.packedGroup 6 0x39ac26a83ff1485038e000805f0456399c1b78e6d09a6038a1b7c7e11e3221d41158e6706a639ac1f98a4309ae372c103884086a73c64891820721e50b369368dfc84e3001c234845d1a9a02bc73442619f4e4f32071ca4307f6038a115c22b02ee1642115c0010b1a39bca378cd1082220ca10bc05f0256085c8778154842f017c0a8946f0331061e26a90cf1cd905b600394470d2a1dd460a816c830300041ff840d1cca334402f808a82fb135c0be81891b9505f626984d71cda40646e5417b8aee38aa0b6cf2f1cd1059620d8cd082bf00040a7c4870975040ea29850681c7022c66840d983123c1a057c3fb005102b65f18dfc8053415c6874007800e38aa006d4091ccd001e0b98001000e33440068dcb02ea40246ca401d889e1e22006c00d03063652006c00719a20004043400780ee06046ca8fe702f5000607280011a9a044c05680011a9a044c6688067022a397c0038e6d1c5607c40818e6b0aea003423f801d1ede03f407280af1cba00a4139901f05ae1a2c3488e630dbe0c8c10c8dfd059e3dda057c06703e211fc7aa868f203d00a60008d4d0226334403381151cbe001c7368e2b03e2040c735857508fe0074301860501fa039c11882711fe60c846fe8e63012a0dcc7cc4001800e39b471581f1020639ac2ba847f1ede03f4049802909521dbc3b687730d321b7c06c8b95042a02ac0b98001008a00ec0188e4f19a23d3472f82cd015d036606c8d951c56003407281c1038a16b2014c1031cd6113c0148e6481b3040c73580071cda38ac2ba847f1ede03f402181c9010a3994014938b015500a600681031cd603a4222844924d239a2006c50d005200346fe80d91a9a037e0e28e2a81b30074286800d1bfa00a40e08e2b038636540969480801b00a40e081031cd6001c736847f003a039409b89ab036e398c19381fd1cba00346a68113022a334472f8e2b1a3a15d41b986df199602b60b98ed2801b007401481c11356398c09b80e5036e0c9c72e80071cda07f40818e6b08fe03f40068e5f023238ac668806701b25302006c01d0052070409b80e5036e0c9c72e80971356398c15a80071cda07f40818e6b01fa02b46688e2b0aea00341b981c9043236540b98051029d02b60818e6b000e39b423f8f6f00764c02014ce2b020639ac0038e6d08fe007407e857503e200a47318d3b1b9602b42a887a10dc205f410a40ad800e13547364085889e4e2c8134029800e39b40f881031cd615d40148d4d003a03f4072800d042a2e540b983731cbe04640bd813302d500360038e6d03e2040c7358575012611fc7b780fd0db21b843ba84a9089239a42e582b5001a1d740368e668053040c73580071cda007407e8113022a334472f8e2b00ce15d40148d3b1cc60e141b982b1172a1b640b28587118500a60818e6b000e39b47158575022603f46e5817b0fae1b7434780de800f00747b781031cd603f47158523000e39940148cd117ea3024020868b0d1a1a4436186990dbe038c6fe8085204e4e9410a8d4d0ade04547a28e5f0a1a0dcc0d18e63024e08aa042c0851a9a38ac0718dfd0386365400e812d015a5202071c0071cca3dbc081802917ea3344604868b0e8a02b400e8e6b01ca04dc0dc91c5030d02160038e651ede040c0148bf519a230243458745015a38ac00e8e6b01ca07142a98dfd1cd204dc0dc850d1a1100a60568e2b003a044c6a68029038a07246fe8d95026e01be02881568053001c73281031cd6044c6a680ad003a38ac29190270d2e1b0c0148d3b13560d4c6e5902d1bf900a60818e6b022635340038e65204e1a7436f81191cbe02b400e8e2b0a46180c7b780fd01ca398c1c2802906e602144d7821300de372c0ae8994815b001c732801d1c56148c0818e6b01fa070405681190226397c6a690270d3a1b7c1b78e6306e615dc10b40ad815a37f40e080071cca007471585231ede040c73580fd19a22fd4604804121fa1a2c34893a51a9a1b0c36f8115042a397c2b783731e8a398c2868d3b034603860938dca815b07040038e65003a38ac29186030c0a3dbc0818e6b01fa039c0568cd117ea019c60490fd0d1e353408a815f016602d472f8ff324be3974734847b1ea902b60e080071cca007471585230c06040c73580fd01ca04640898e5f1a9a011c227902701c61a7436f836f1cc60dcc1588217042605cc250806f1ec21a0a014ce5f1c56398c1c289ac800f00a466881131a9a046472f801d1c56148c7b781031cd603f4072857701c207040e285531bfa39a4071947508f602b418783270002001c37e8e5c81c305b40148cd10226353400e8e2b0a46040c73590bf0dc21dd413080e107360e747338e690892330a130c1031cd605b4715801d0a4642fc36d86990aee00a466881131a9a046472f80fd21ba02ac1308449073a39a2291c1ef03da398c115cd3b1b9503860898d4d003a180c30280e1008a010c7278d95025a31e20b6ce2b003a180c072817302fa01bc6e540299c56007430181031cd603a4072807717ea148c6e581ed033215dc3ec8e6707363cf420a863b01be1a4434a86df0eea420c0b68e690aa635340148465045604d448945538392154a0b6c1031cd611ec0b647d989ae1f62014c01d1ede03a4014926b025a04dc2868d950fa71d846fe4523803a0394099817084c3007407380e104e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x399c7358445089639a4787850d01c637f40f9825081c712240e0800124be39b4715870d02ca12e203fc1c1004e15bc00380638dbe1f5c715402987260fb4023856f000e4f3c1e793cd1cd6036c7348e2b21ba09cc68887111cbd009e003800101c60fa4031814f1cca009c01481c100fe11142308d4d008e0544668841b010e399c6e584d704e202ac34d86970d762ccc5f18e6d1bfa074c476865b08bd09c6031807f004e11846a6815f820238aa0a8cd0f01fe43e203fc06302be009a014c02700c6000401484610d4900a60148cd1000238ac07180630836399c0438dcb09ae10944b5928b14d23c8c1078a328053038c6a68063004e121c01480e307d2001c0318027090e000425d8445200e09cc846402987d235340038d0f0d1a1a640008e4f0976111480388cb04e609ec72f90312055009e0a78e650002009c0438cd10082038c1f4815100fe35340008027010e33440a78e651cd20e5434586910e8a1b7c014820703fe39b47158dfd278e1bbc0e084450d4900a603f8d4d004e0984014800100c6009c043814f01c610a4244807f1a9a11ac6688e6503820764715864f0e1a32b473642618252520203fc001004e021c0a780e319a23994734839507d2001c07f844b253d00a60008027010e33440a78e651cd20e5403180e307d2001c20c8e67090201fc6a68d0f089600a434584d30e8a39b4219848b040e449203fce6901c6018c20c8e670902053c7328001004e021c668804100ce02641f4809b00fe07040e88e2b1bfa041c37a870d03d61a2c736875d0916081c0bdc2ab01f501fe02b9033004f39a40a78e6500c6038c1f48dcb004e10642128e6719a2135c02093cd0eb61a5403f40279cd2053c73280e307d2009c02b80511a9a4a7466840279b96018c071802709aa135c7368e670916106c0bd819907ea0d5479083e682f73344734814f1cca018c00381c11892353423581d103320d54796935b0c75009e6e58e69029e399403180e307d2001c013841b1cce4f343a987570d323ce45f18dfd02f607040e88e2b1a9a011c0808ccc82f7001c07183e900c6106c73393cd0eae3ce40a78e651c5607b40b0800502f611142258dd11a9905ee07183e9279a1d4c3a4814f1cca0e541d740279b9639a40a78e6501c60fa40038cd10082009c0a8868b0d6e2f8c166415199a201fe003807e804f053c732804101c60fa400381c1189235340e88e2b1bfa009c37a414f80c6038c1f480070842104c6688e67029e372c26b81511cd200a49e68d4d0eae322479c81d1015905466688e671b96135c138815e829f018c000815108ba053a0a8ce6901c6018c09484131cce1084668805f07d2001c0bd8c8902a2353401484d304c105ee07180631c56104c7338e69084233441f481c1202205ec130cd811cd905ee2698261278d018e735817b00c502162248d4c80c702147328e6b01c60fa400380011c56043c03184170846021c7338e6f1b96135c23e801303da0aac20886d9190e17941b8841d9c12397a208c7510d6e0f3c00b816086a3043c00380010d4a07ee22284651cd211ec0b184a880c7001c0318506834b043c003803b1a1e1a3434886990dbe02ac8e58be7088a1142031c12900c61ebc73640639cd6000403181c1034a372c0438cd11c5607c459f41a580c6070473580e307d2001c0fd84d506a233440d286b702c238ac002870a86a3018c0e08e6b010a399407183e9000e105c73384111c55018e0318e2a834b0fa400381a48457105473741a582161a2c04040639cd6018c6e584d502d315c4534406383e239ac087847f0ae2021473280e307d2001c000808719a2019c0b484a9088a45346a680930076343c031868b06e208ac0184169821e001c0b1d08b0ee1021673580e307d2001c00081691cda15c423f8e2b010a372c0438cd1288e1c3434a81c10eea0d4c7a4408583e2043c23f8571000e135420e81a50aa214340428dfd024e26cc5bf86c103821dd41a984a8810b001c095808506a606e425482010ee23ccc73186bb06a2058a042c1c103a202146a6441d821e001c3ce87a10ee61b8425484a10fad05a671581691b96081c87041699cd615dc08780e307d2154c1a9841d1bfa04ac10191c502d206e220ec0070ac639ac2bb8be71a9a043c643855306a6038c2918cd10d061dc46618e67083a37a42d646838002154c00385631cd615dc5f38d4d0136043c643852319a2038c7e193cf1cce107479f85ad874e398c1b98e5f1f8e165a2b1ce6b0aa60d4c071852319a215dc08783e90dba1b6c3708fc30d321dd49e784a91cce11ec20e8e691cde179472f822f206209cc8958d4d224252022a9c1ed1cd615dc00381c1217e1b7436d8fc30d761b1434c93cf204e399c6a6849503a237f40938e551f4a0684a0e8f190a1a15941048e6311be0d0c474452382b639ac2bb800700ee141e0cc890e894307041a9444d9e760f4a208c10f0aea2ccc36c87d686a70004222844f0d4a3532115c2ab059e0b8c72f40e38fc2038c73280011e3208ac43a83531cd63f942b1850d000e3344a23868b0e8a34247348491179a15aa115c22b1cd90dbe7f28cd084573c643168e2b01c6399400380010ae611347338f2f1cd20e54241822b19a20104203810700f62fc4345850d0e8a2f542198e6b088a42ea115c87501c639940c48f011b96) (ReplayFast.packedGroup 6 0x343c345875119f639b49e2814e809b00140098e6507da009c2b7800709ae43943ab8f390f0e2f8c2848dfd026a04ac6bb4029802639941f68005004e15bc000847d06a6041401484a919a21dc40438fc3279e372a009c027002614c40268e67011202147348f0508c6161a044c04d1cce0fcc1fd82171cd502160028001002637bc6a680270a6215bc0038481072e021466880871b96135c71583cf03da040403f87572562071479c86df1bfa348c64386bf0692080473140858902001400080131bde353401380071a1e02bc34a84d30eea39b4062857b1cd5017e1318dca8027004c735804d1cce3c2c66883fb002639ac7858cd1000a32246a6804d1cce017c0038d0f0d161adc0ab81290256372c6fe84d717c5004e0268e67000a001c000847d07e6004c3b8876d0d1e022473480851a9a343c66880871b9638ac26b81ed0821021623286a480270134733808507e611f424d80270ade001c0098cd1021602b406284a91a9a39a42228d0f259a1a4421586df0f0e163409a850909a639b412d80d88027013473383f308fa126c013856f000e00040438dcb239238ac26b801303da043c15584110db2321c167841c810b0fcc23e800500020e7473480890ee20314668946f076a38ac8a6808519850316013856f021602b404284a881130fcc00280270ade001c7e1868f279a05f46688d0f1c560d446a6404d80be00041cd804d19a2105c04481891b96061c0628e6b0302290a062c04d19a20e6c781404d809a5024735404d818a3534026802701be11142248e690142123c787849b000205dc73785e51cbe0afc07d855b1fe9037e003840d1a1e1a543ba86910dbe03fc00280270ade12a423f847b1cda39a48e280d981c637f2062c005000e322473580c519a2042c20681630159031602f8001082e022a026c39b000a009c2b7800700020484094812b1b9637f40f9804d1a9a1a946448e6b00ae061c0b086c10eea02b4a378cd0815b00146448e6b00021a94013856f021610340d24057800e0fa420b8cd1021607ea026c1291b9604ac6fe839b009a105c20a841319a239bc73580df02c901360948dcb025637f40f98121004e15bc003818702c21aec36e80e280530014013856f000e0d4ca23902f1e91001601380051a9a031400380291cca01347358e2b03a237f40f5856f0382043c10a86dd0d1e511c66886e10eea3f0c36c83ff0b0e02b402b8e6702fa0f4a02bc0571e1e12a42238e68815b001c0148e65009a39ac0028d4d1c5607446fe81eb004e15bc0e0810f042a1b74347944719a21b6c36280010a1a5074056405788f6015c73440c5800e00a4732804d1cd600146a68e2b03a237f40f580270ade070408782150dba1a3ca238cd10db2161c5df80579bd2172c73190ed1cb901360148e65000a353471581d11bfa07ac01381c10ade001c0268cd10082041c10a86dd0d1e101c03d404d800a35340e88dfd03b2015c0e0802700020134244841b011206246e584b9024e15bc2308e691e1a39b428784d509061e62026c0291cca00146a681d11bfa076401385391cce0fb40268461095e39a47868e6d0a5a134c42b404d805239941c9806d000a353471581d11bfa07ac04a81d900ae07040138001018a036414e91e71e1a393c72e8e6d009a088467d87530cf2021c07040d98ade001c72f810d042a1b747e18cfb1e1a39b2014c0051a9a38ac0e88dfd03d6070401380292812036410bcf0b19a10366733856f000e041c10a86dd0dbe1a3c06c8e4f07f6508a06ccbf308d22f6414b8c411cbe39744818d1c805300146a68e2b03a237f40f581c1004e15bc0038e6b021e085436e868f005203646689021203d036673580291cce11f471580270ade001c0e0810f00020fcc06c4029800200a4a4d8cd0805300146a68e2b03a237f40f580270ade001c0e08e6b021e085436e868f0052407a0d2c44508ca1aac2544029881a39aa002c0270a7207042b780a3005239940028cd11c56085c73581a507d240841cd83df2599069607f80071a1e06943488e6d0dbe202a10bc2171bfa38ac0028cd100523994013809d01fe07042b780070002502473383fb1a1e1a3434886990dbe08549e381ef1cda398c2458b831dee39745dc8e5e842f38ac0028cd1007603fc05180270a7207042b78007000206745f381e30dba1b6c325868f0d32343c05583e9088a4e5465b858282cb07cc01d8007081e0544687844508921a2c73486c3283a057e2868f08800b38ac0028e6b004e00a4732815f000207042b780070b0e018c73383f308fa036603f80ad810e372a03fc1ed0fae135c20886d880c7105c8684005804e00a4732815f000207042b78007084203646e58e2b0fae1b7435d80051cce0e6c10b8187015900160148e6501b2372c0e08007004e15bc0af84211c561f5c36d86990dba1aec0f6800109ae058400280ab088a4862014c15f000200a46e5806300fe053e6fe80270ade001c2038d0f0d221b7c071cbe71c5501fe0438cd080c73c94014c02909ae13547338e6d008e0704013856f000e01fc222806280ff009c02381c10ade001c03f80638156018c34e407f82b60c7402381c1000e319c634844f089639ac73494bf0afa3c3c7978cd11c5603c40cc880707d21f94a0980dd1a8100a6013831d008e0704003807f0eae1a7401490270156)) (q (ReplayFast.packedGroup 6 0x399473384cf07da134c06740ff800202b46a680c51cda118424380051b2a001c9358f0f0886399473383911c56133c1f68734818b02842928203277a075478692a11fb102b60028d950002028c0218e2b0202072405680171cda03146fe852504063c147dc8e65099e03fc6e590750ade0dea07fc525278a04a40df8337227637fa062ce2b015a39b40028d950392005c09281eb015e081c07086b10ec6031473286db1e0a1b146ee40e18dba0382056c42f01fe00146ca8007020207c40e48573002e085406c86dd1cca3f0c67d80ac81ff334407f805e80e32b5c797405f9cd200146ca8cd1007a001c0388e6b081a15c403d868b0ea2041402f8e6519f6399c0b6879b27d904162498e6880bf01c4735857119a2103423f8007000a365401e807b0d2a1dd425484450d161adc67f8dcb0d221e1c0508067000249a428680ab01f60aac7bb8dfd0262017c9a88f2f20a6399c09a84d30a11017e6688e6b081a00146ca8007007a01ec34586b719fe372c05587970ea215c423f805f1cce10ac26985b51f260f542a8854f073207f42d0405f80be08aa055c0051b2a07fc3e98e2a80e33344000848700e212ec0028d95007a001c222846108ba3534732840702a207247154071800a3654668800700e212bc22e8e6500f3101c267819b127101c60028d9519a200f400380790d161d4435b879719fe372c0388e6519f6399c787850d236637f46dd8e2a80e315bc782850d0a7e028400088270826399c48184d30aa207f48438e6280df00146ca803d000e121c2448e691cce0fec269801da0ae01ea00bc0051b2a005c0918dcb024a01ba00bc0071cd6005c00e814f00e233443f28273015601840828e5f04ee403472e4105800243c2055c273014600040a391df04f501c600b8001293602ac2228e6b1cce005c02a801d073a028400083c1084639bc08284d309ae39b46e58491040e03ec15f8070820b39ac00e8017073a02ac22280550782108c2528e6f000a028c2f28e5f1e1208bc15f8e090ab643a44e440ab9cd6399c08280051b2a010c055869f0eea330c715414f87e609e4733401d802e39ac08280051b2a010c00380011cd21124055869b0d62052400e8cd1029e0fa4a37414f802e001c0028d95008639ac7348449003a334408280ab0d3e1dd423d8001095213748a5949b1ccd00762068150802f39ac73283ff1cd6399400380051b2a409c34d86b1020a133c85680170039051e6688e4f000e327c72f4129a57e37240df40e383da00146ca812300d2072408080430132001c0008c6718d24db452586b90d763ce42b786991f1a1b746528147088a112c732805508420f0425b83911cda08dc33e40c5800a36540e18125000e03148568cd101b23992070c0011f72121c0028d950d8e42040708e5f20560af418840e1800a365409281eb0d8e068c2868007021a08542b784870ae6159473640df800e0afc1648e5f0112398a06cc39d00aa108416e40c5800a36540f587811cd6041c9e381851cda39949e58f051cce14341fd8760815f07ac0028d95024a372c0578cd1020e25640c286c71cca068c2868f04815f00140ca8dcb1b2a04940038f071cca42b435686b7285e02b6a5f8e668113043482d4085800a36540928485000e134c3cc850d1e0a3994026ccfb26e242b2009c0010026526c009839b265a39ac668810b000a365401e800707d2105403d8e6f0d221b7c026805fa42a00042f283ef1cbd01362b78587005300146ca8007040e080c6e58e2b1bfa070c3eb4027a88e40bc60a4013800a3654732804b1cd6000426783ff0026372c0918e2b0b0e07b424a86f30392070c6a68dfd040644d42c4866b004d004e7328e6b07fe00146ca84cf0096161c24a8207002614e42c4864b0cd60784013c56d0a1a14948fe8e688027161c7158e65000a36542678013033625a410380051b2a00040e481c31a9a37f402780c3226a4f142374013800a36540038f7511f6070c6fe4005800a004c732804d1b9604a40138e6b06a6373466880df00bd009e013804d1b9604a40098e65000a373466884070109009e0148e670912009c79e80051e3d009e0008005004e12bc3528d4d0d221b7c0268dcb0ade001c7158be700df46cc6fe404d809a00a48908e66809b004c7328001009a0fa4203836e809b056c002804d1bfa02240378cd0811338ac0098e65000a009c2b7800700ee01040cc86910dbe2f9c83b8d4c810b00140038d0f00bf52046a6404d809a056c0148e67000a009c000858700be06640a9405f80a24faa026c09d02b601a40148e67002639940028001092a080c8e286bf01f639a428682ab0132054c715819903da0144045841b1cd611ec08793868083010437a4029800a00a46a6804d04c2372a026c04d000a009c29b80131cca0fb400384d7148612bc735846f089a37f409591c50b0d00a602680131cca0fb401380291cd612bc02f804d004e004c0518537010a11d2026c0131cca0fb4002800700021a946a6804d1cd2112c0448dcb1b9a33446248d0f015e1a2c26987451cda346471582070d0102260268e690902000400286a51a9a004c732844b008e0e4c1f684d721ca1d4c3a483ae809b000400286a51a9a0f0c013856f000e02146e584d7009a240c7158087288637f2043c9a517cd02160098e6507da00140038dcd19a2) (q (ReplayFast.packedGroup 6 0x38c6a69133000a365409180131cd2120c00383e90836013473340299e721a440028f651b29003600580051b2a00a46e5800d26da3ce43488f0b1eca3342006c4d9001900a60148f0b19a201c46fe809d03fe041c03380131cd2002c24181f10132001c000857300de05ec751407199a200146ca80131cd2002c2878dba80c700f437a8fd3210500a60028d95038207246448d4c8017004c7348e6d0016120423d8e671cd600a49e58e64805339b40098e6900161204733847b1cd600a40028d9500c6334401e86f50d221b7c34687490d161bdc06d84790002133c1ca83ad088a112c2188d4d0ec2026c6fe82031f1603ec0168e5d01be397c0e091b725da393a031ce6d002639a400584811cce11ec735841b21a239940278207284e430a027c0051b2a133c0098e69000e372c0ca812324de02bc6a6402987d2434473284050051002e736800b009e01c4735404f80160a6c668804f1e163992027c00b07d20fb42028e670053308c737400b810a398c0f78e6d002639a404c80051b2a00040058cd1007a041c37a80d90d1a1a4415882b50d321b7c72f8f8b01c200a41018d4d0aee37f41498e6b038606145f98e64801702147318e6d002639a40028d95000202b4005804f056a3e2c10182071bfa065409281c300c63c1c73283950ec60ec43a786b480c700146ca8e6d0002021473180ad0016013c15a8f8b040637f40e18125040e372c0f780071cd615dc379807f1cca018c733400b9cda004c73480051b2a01a4005806d1b96399c07f8e6b00c639942678447018903fe0368e67000a36549e5841b1cca133c46440ad9cda00140878101021a39ac6a68e5f013600b46f1820322223c2c2cb404f9cda12640428e6303de004c7348099000a365400380010eaa1a8c3ae874b0d321b640708d4d0136013c05681c10386030c6fe8445040603ec15f8e5f06e608642b78577011639ac78084211cce4f0473240ad83de004c73480990eba1b643aa874b000e42c404490bf0ade397c7358239084202b473240e183de00146ca80070392005c8a08089042609cc72f83711a2103660338f850de9033e0e081a5229903160098e69072a00146ca804b000e0eb43a3874d0e8a1acc21981490a1a07040e192bf1bf902be2258cc8815b004c7348395000a0ec46ca404180ce101c0838f850081021673680131cd200146ca8001010a399402584cf072a02bc668840700821a343a483ad089602b2057c0051b2a021473284cf1cda004c7348007000237a479f8d4d013a112c66481251bf902160578217015e02141fd800c810b041c0028d95007a39b41048001015e122c8028e5d0dea1a3434c80851a9a07240548bb904e6397c15e9126810b000404240af9cda000400b80ad9a9a021604d8f3e80e30fa41ff83f31cca43447334017800a36540e4801680bf3ce49b6404d900a1364360875b21c9004e0568d4d00be013c02680131cca119420b91868027004c0e0804d0742123c0628dfd015e39b40fb80051b2a04940568d4d000e42b435686c30346143422184611cd61bcc7154013809a02b46a6805f009e02bc73680c51bfa00146ca80070002030c23084651cd639941ff8571099e01c4285862d0026033c27d4071800a365409280070f063e3406790ac809b02b46a6805f009e02bc73680051b2a000473384d3009a030c222846108ca39ac73283d328964f02026c0af1cda399c269890300be00146ca80c51bfa04940568d4d000e07040268e6508ca0364735857102be1e6202fc0af1cda03146fe80ad1a9a10bc0008cd100be03fc0848e6b1cbe121c230807105ca399c1fd80e10382513404240e189a600146ca8007191204d473284cf020633ea057c0af015a35340028d9508ca3994267804b08c239ac1ff8445018a37f4092800701c242b435a874f076503860028d95019f070c71540af800a36540678e65092203146fe80ad1a9a02bc012804f0886334428684070ec238aa057c0cf1cca02b46a680010186070471580051b2a03146fe8125000e42b435881eb0de639ac0708207015d033e06280ad1a9a0014000920308c611648a640c5815a35340508001019e39b42928203018a07048e281bb004204dc0608f3f22b903160628e6b015a35340678e6d092214949358e65000a3654267804b020a372c715857721f504160678e6d02621eba067c0c51cd602b46a6842f000a3654003857101fe042c71581f1019e043c10a86dd0d7633fc6e581ff0262051c7328465020a0284000812901f5051e0878571000e07c410a86dd0d621b64050842f000a365400087630016003c082817b0061042e0568d4d085e031473580ff0ae211fc0028d950382374422284651cca012c26783ff021612a43b8874b0765042e0628e6b021e38aa07fccd10216017a062c0ad1a9a10bc0008461018a39b407f81c11ba2334402f81071c5503fe07f8527000202b46a680c51cda11840a38b551ba232247158cd10e1a39920a3c0ff0a42001400080ad1a9a03147368461090e10bc6ca8fb9028e37440618e6119124bb4668805f0042399409a8109036e133c4e38e5f066a4b448fb414781fe00040568d4d018a39b423080a1085e1e4471581f1019e04a4668810700bd04a6155804f24ae00e41398265043a397412f91a501bd033e2b980051b2a001c1c8839d0742) (ReplayFast.packedGroup 6 0x36042128f1b21e600843d740bd84fe0a040e74027906602f450d89f10c1a009c82a82890cde14e40708a4d0c4a3bec4ec815d232a281c5f78a2c82bb009c82a866f0a723bec4ec85d113e202f450d860d0512241490789f102862902070c02720aa4e04503853f0cea0cec19e8a2d01c24a42083c307020d02f682a8027066e19d44194027817a29340138a2d12ca281c4f88a4127621c4c062cee5259d009e82a80c5060e3c8c4f88a0705d219c40138965051205544ec85d11831055619c859523e62fda062d055140e27c4174867112ca0a2448292271eba41a452380c513b20ce452094690b9e3bbc51f40c593e218340aa40bd948202f44168a46817b27c44b28a07183618344b280f1148a009c1448f5d210a1bb451f89d9017a29040388a1a804f259482a8843051208d44f8860d02da05943128a07004e4bdc52487131eba05ec52380f1148a057418493dd0b1a42143768a3f13b2252429b8131053e031423b415da0aa03c4522877f0e3e18841748289060e241452184c702ba3d9c2ff83050682167496b853f09b505ee50392f70e2a1cec38d87a50e3a0ba482a860d0512191c0bd8a2d060e41a20bdc20f0d0a0de41a092d70a7e178c2bc4165948229344b289f1046a05920b6c96513e208d4520905502ca3c645264165940e4bdc3898ee51eba183482a8843051219446f386ed0b9e276451f80270bb229248ff8a1a82c7173c0afc60911a1055614486ec804f17042c885c11aea44fc0134151841e35720a7c60d0cfe17f47ae83a723b20bf20a4d215049600ac829891b28c1051e2e39368826f067c8ea91808263093c48d41298c420d2c3da41258b6e47ba087c2d925320c0a085c3b72465041e3388388820b1904323872f1b82431c8c0854b044a217a081c60d0ba21f6a07fc04f09d5038e1698a3c81c30c6c51640df8fa213ba06dc6410f4d036629b9168819f0afc83840c581ae157c31287f31f7a03c406793f3018a064c60187ba81af19bc31287331676160a067c55f0c4a03141de8192818b1894a4a40c193260bf2057c1450bf902b60568cbf021a3382056c109020e38c2055c6671a76181a042d0670b2101fe70b8ddb1c7101ee6258adc80f33df48068ec680e3067c774406f86b24a1a033c3bf07720cdc93289bf035e412c873866b1eb60cbc5bd8a932009018e1998f8280b718b4776813480af4a5c09a404f849608f411f9461088200e2026d07f1c95012e1e5858b0b3d0106a758194805b14dc96840298f723fe2013d2b327de1abc0309022803b16dca2b40178a6a213a009c4151efd003616989ee801714dc09a400791fa0be2002c051031e0552000ce2b001a005c6a6801d0002019c8fa4001801600347358575021e004c734848303e202640028d95000e00a43aa86a321621aec7d881c1038637f402080271cca002c0028d950736000467f8dca8003000400680171a9a009c732805b018209cc04d8131257e44c401c8267061e0c9410e8fff1cb900a60138e65003a00a46e5802d129a01060068e6b1cce0fcc0098e69072e3f0c0068e6b009a3e4a016c00d002e35340138e6500b6026c0058e6b0aea043c0f8853f002600146ca800700021b7410a82190382070c16780c11bde37f472f8293053a04c495f85f724f214a2014c2ab001a002c7358575021e07c400380010052397c01686bb0dba3e52016c0051b2a048c0138e65003a002c0038805129a399a014c0051b2a048c0138e65001600347358575021e07c400385e5059e39bc10c81770dba399c35d8804804f007400680171a9a002c7358575002639a4003802723e90076005800d1cd615d408780131cd2120c0028d9507d20074732804b072a111c25487710e964efa00ec0291cce0fa400680171a9a002c735857503e200146ca8001082e33440318057003900a61f4800d002e35340058e6b0aea043c0f880131cd2001c0008397005239942698f930eae3f0c36f8771019e42fa014c0131cd20e5c005800d1cd615d40878483088e12a43b8804d1f863e4a00ec1c1229900360068e65002639a40028d95001600a46fe802d002639a404c800d1cca002c24181f1003a010466880051b2a133c1ca800707d2106c39a8e66805b026424181f1003a010466891b3009d00a609281c30a1e1d8c6728cd6803b002c000801d00523344016804d285a399a026c4d3001500b620d806e80530074155800b00520134016806f89a6399a016c3e9000a3654000848919fe48546e5802d01f50136006807700dd00b60098e6903fe4f6c055401d819a00146ca800d1cca012c0098e69000e00b4668804d00e2399c91e801c80e312241f28a4308121694737406f99a239940028d95000e01e2026c0051b2a0034732804b0016001c1f4807b0d221e1c2b991c0805b004c734800d1cca0e5400580051b2a001c01683e908363f3c733402d809a372c0378e5f0556003473280051b2a00b40928dfd013a07fc3ee8e6707da290a016c04d1b9601bc72f8f151c9e035c066800d1cca002c0f880131cd200146ca8007000200b472e82b50442398c4e2908704721b7c04e809b0ade2e2410a402d809a372c0378e5f013e004c734800b090600146ca802d047207fc2b78dfd038637da037c00105620ab47318e5d013e421a026c0131cd2003473280051b2a002c9b6802919a2)))) (q (q (ReplayFast.packedGroup 6 0x522423b80bb033509ee4e08bbd041e304213cd0150551066e0508aa482ab30942e641539ed20bac5144107820e433a0a5d3fd0b05041e24a90db0b8a3caa020c041060e07ec0838bb700820c1c0fd814b042a054c6a4810709da138c0138b6b141627d49d092250c460ba453087131eba3b9438f83051ece0d040aa8a6527422984931853f197645fc5274155941607ec5b580f125ae2974263877f0c4614fc9fe84db18a216742ff414b80820c1c0fd81071eb22eda083c041060e07ec52d8155020e296c9c9814a820f01044fb830703f6296c5068a510b9e041c53793790281055627a8a688297010418381fb028313e4013413f8b9e2b22083c63f26f501be818806e80c71ec47bf8c42808319c431e85c700c601044fb4063804e010426f89f480830554338863d0b8e05040a585490ce218f466a819b1efe018c6478107028204fc02085b51e32489438c87130d0e3b948f191ff068209e424d87f5004d09e62f385ed0ba2173c1658387071a0cec1998339153a22f4550414b8ce233540cd8f7f00c618f46478107027e05042da8a430fea126c0a587190e261a1c77285e70bda478c8ff85d105960d041c3833306722a7a0aac13f0282498c3f387150297041c0209224820f19c431e85c7008204fc0cd806319aa3dfc0838a07063a054c94d8a0c820f19c4031863d0296041c503414b9486247c27f8b6e80c7066c338863d1e32018c0aa410789be052a031d12d020e3c4c031838482ab1634338863d0b8e4794957815515210506338863d0b8e050478c827902823c6413d8c3309be297a13dc4e509e2296a13cca4317fe13745f6414183363c6449886710c7a05040ae8d810c9a041a0cdc19b0ce2171c31e420599a6101c1fd8e70833733540cd82051e2a1652102c6711e3233540cd85950d4e0e14031838e8337009c8f0849e827f335409f8a79033619c431e8cd50b8e290c26e8be883373354906415b894e009a09fccd50ce218f409f85cf0ba2056c0cd8c0b0b8e137c5ef419b99aa41f4565819b09c6245a0adcc0520fa2b1209fc31d027e0104338863d19aa3c642e382050c7e056c102863f04f22dc48dd89ca84f3254426f8b52840b30d461384df1801066e29b815c82b730ac5b3413f827e3354589413f99aa2c6c1408671027e05040708f1919aa223c33886390c0614c41be8b570e620af482e87e305c10506338863d0b06161c3268bf7020e3ef42ca413f89c62402020c1410082296a083d12d071d01060a08f1914ca19c40838389020e050409d8041038204fc0ad83570ce218e4301819503360e3c8d98119168e340c197415b9e3219c48d38194820f041c0a0813b008207044fa82e9027e19341998a1f069e06540ae815b2772297a020c041028225a2020c14102760c740208a5f09d224220a0c279040a0c74338813b0c7a25740a081fb033606540ae91b30a6e2d5c6e8912d099e34e2102c279027605140a1831d0ce23c640fd880f032a0574326853106fa2d5c3988205057a0f6c8818dc305c109e613c89f70286051413c896b027609ea13cc279050313744fd4279827605140a1827904f701040fd427989ba25ba083c10713d6282c0a28671133618f42e384df140d052e13c8a5e820f04ec18e8041020e2d8452f84e91239041e18e813b008227ac0a1891f09ba2482020c33b0ce218e43018f19020e47941c7819500820af408c91b3040a00840a582e11a2a479c65542798b8e13945a640418ce201041c44271996a388c1fb8e1e84cf18243d387c70c5e057c9a241a5834a2842131c4011f8109864ed82d3145d096e12d847b1c8d096e72484811c9907164cd84df133105460a185fc828f3f7451240df81be11142e784a509ce151430d86510ade348468384bf0fd61fb427484e50d0e1e942f58579028e31dc6ff848d0bbe12ec2cc811b188a346c3cf8692828f07048fd90e3093215ac1018c5f0386071462b86a51899037e0a380df20f651ea06fc4e50a8a186c06f87e70ca5037e0a38151068e139c38a878d2766037c68f93090ba22ed45f28beb16462aaa06fc78d2766051c0a884e7061e1944570830f16022bf433885331646037a0a8c6570fde1d0c3f3831509ce13742728caf176a2be45f28beb1a3e2c8c2e88aaa828f054413081c1028e096c2728bb284b7096c31385c10ce218da0a3c26109ba098c32b87ef0e8613a40a38caf1775098e1a78b5884c3139c26e8c06828f051c4a1425b84b613945ef93670fce1c5457b930917b9096e27289b484a300545a08ee284733a6463f423799f2499486a892a81bf26f42e080de845f185c115cf5d0f924bdc632862e844b18242229085026a08867ae92ea826317640d181308433183428089c30c8e0b2c11a872f21d60a8210bc34f268d085609f814102862572109c17f03f5082631f87a7040f1f9c96741ff8a723bea0fdc90b03f6244c270890883f707ec48a937903fd07ee0fd8907036e4e4c0ffc0271216137c48441fb836e18fc337890b0b9e242430584df004e1e9c9d087e71222498c29f8549070624320f9c4df004d06de487890909ba242a0d2ca05041e257a0d1c66d1a9503fe90a80fe8097187c025408983de02220c3c7f91d11061655489be83030804191417da03a3b2a0bdc42323e505b62e98cc482cb17448b3415d8cde03867a593f10b06) (ReplayFast.packedGroup 6 0x2fc065887d1122183418140bf812a0264452886b017e21fa065c34b012a02648b88fe124ed005e0078337002e003c0018185107a032c52f88f710f6228c305858505a63b42065c0d110fa21a4438863f0c1a032a068c0990126025c06885d102ca1c143b5916b11ba221c306903c81a3024c04b82bc817f040c3c99170801f02fc00780030132024c04b836701a2035443688b511260d2c7418d6505a63a5c15c900a81ab000c00780d1012a024c04b80d510fa22941a182cd27fd0356001800f01a2025404b91810e5e1fbc06a88a30f0a227a06ac095012e460439787ef0e561c0c188887b263621da068c095114e231446188950f861cbc3f78d37117d02fe04a80bf0a7e034406a88a7112a1f0c7fd8d3281ab000c05f853f01a20354082883881ab025404b830510d9034e04b86ff02c90346001800f01a902fe007800301aa025c2e580bf001e0344453836711260d2c74240d18006003c05f809701a2025409c861b165e034a09cc8bf001e000c05f80d1020b0d1c09c40d1812a025c437886d060a21f205fc00f000602fc08280d110f6151443b40d18006003c05f810501a228942a288b081a3003c00180d10006003c05f81050a86025404b83170e561da409c88c1087a455c45c4139812a025c18b872b0e06024c0b24105812a024c04b88c510fa041445a40bf801e000c05f88670a8a0342095c895068e224a082c2cd062d03560498097118a21f445a82dd1121034604a8093012e230c47b8a2510f60b348c0400f8006025404b800f01a203542e58e0d1bd6323404a80971a16212c7058e030aea230c169887a81ab034400780030b96199404b80951c0a32344258deb1c060dcc43788a701a7220c2e88b0681a3003c1bd92d724f608041b2400f8cd2000c00780d10132025406986651c4a37d42b9885881a7000c00780950132034c70c884b1bea38441b9883c81a7000c007866901a307540eb864e801f189469e800f25ae37e47f4400f8c4a024c04c80971aaa34f47ab940b046216c46b985d5178a31ec6b68d2f09b22142001c003001e00ac06880d31a7a035496b8f6d030204e461c40d58006024c04c80d3005634f41b58d65001e06fc69780d11ae6135405f40d389260344015800f0006172c64680d30c4a2c6496b81811709034e6468093012e0dac6a880d5248e3fd406940d5812e024c64681bf1a52355c7878d5309b202fa069cee7006a04ac8d4844281a3000c04a8093012e0344101831a81a34ddc007c003067a14d4979833d001e005e3349284801f14d4001833d03c6005c87180e90a6a06b4001809101a215a400785cb067a0a9c7f881e6801f15a42208535067a079c0a68aa304f209a4788800f054d034619e800303520a9429a80910132024c04b85271aaa35946b982691f6e02fc06980d10c61034e04c809309aa34ba05fc8bf11de0d1c45840178122000c29a80bf067a005c068c14d03cd02fe0d681a9067a02fc01c827904d20afc74a8014817f06a401b8b29161d005e0d6853500060cf40f38ff105522e94171400f8c4e305a001c33d002e19a494280170cd2000c05f833d04e6070404a80990e7e3bec0ed943d04a6003c14b85950b22171c0bd84b523123dfc65a82711c4638042ab8dfa801f003c0698095012e17349188deb1afa342c70386f31c15032e14d91568173428c44840b3914e428c4414017817e09cc06580d101a6035404a8099012e005c059802b0172230c46d88f1144a173c8c081050e5a17c48b040b9812a0264049809706461d948b58325117102ce47b831511b9005e00180bf0a6a02cc0e880bf012a025c00b80b905ca0c1c7058e1b052e0a4c1618b5108750c1e04a8097094a237445691810e5e1fbc3c288d685cb02fc17284a511ba0d1c45642e5812a026404b8e230b96382a0e8cd0b0dd642a205cc095012e22e445385cf160e220a059c003017202fc46d85cf002e23dc31f88c3012a025c51291810e5e1fbc059852b0a7e34cc45140b3812a025c1348c5d0c8d000e1838003035202cc05c85cd04d23e2c5514003860e0b9433481d1017e09cc0e080950132024c04b831d037e000c191876522d622e446e8325915a236474e91808647025404b872506462304479918111650c8e3928f63012a026404b91710a2e45bc45a40038196000c06880d301aa025404c88c311b623dc4788a250b9e04143058c6118b641d462a431d860e092a18ac0950132024c47988ef22d6456c801430785ca19a41838297034d0c1e05c80bf0b2a16441ce85c707810b960eb8efa83b34fcc14e8315060e4e8429c866f0cea0cdc82784ad0b0607640e9820323620b9421287f30ada149449341d98a7219bc2c18337063a076492b918b00421ebc172c193178e0b94480431d812a024c04b831b9a6a172c69e43158cde2fec183c82f060e19d2188c093012e0592183c337270214fc1838311115e22ac26f88b086230c4445f88b709be22ea188c093012e0b72183c0950132025c437887310ee21b443590a30c461cb4597879310fa454c0788878860b21ac30e8b2e860705942e88ef085cb024c04b88010ffa1ffc16ed0a3059b1cac15ec70302c90ad698291528563454c3c59164855b45d4851429f812a02648a98edd11c10a76020886285371dac908428190e22e3c436419b9dbe1f2c9cf40bb8a76)) (q (ReplayFast.packedGroup 6 0x5e5858991014e2a32007c3c7079a290a001c00f0f8e000c41a86170c5e16dc42e85d510ce005c41a800f040d00b607f86ca801f1c9c048800f005a013c46a80bf026222ba027c00f013202543c69153005a1c9c027888711b2428c0b2404f849e02440988066805b2134016887110d2026404a878d22a621e439386cf0126428c8b2886d030a2042016c09301a6005a007c003088a003c09a87150dfe08d401680b8801f11140658235088a1c9c38a86cf001e4bdc85180b30056224a007c78d0e4e005c048809710fe003c76f804f110100b6049809728e5005e001802d01aa18bc2de85b710ba20bc2da8017012a025c2c88235255a16d40428591004e42d441c92c502aa200c80640d581aa000a00bc003002e035630b8615113d005e0018017005a025404b862f105e487c11a92ad109a20e4279833321ea216205fd0a3111102ce04a8093102a459444d400f812a0264007402d8f8e1e343b38727002e025404c80b3017e19b40d18067005a1804851800e80cf1c9c04a809700ce21fc1778880817f02cc3e383390f8a3b943b3809101aa21fc4488217110200ac068813109d651844438cb9017e042c44240d581661f1c3b3872721460354015802c81ab1f1c0338715012204c4275804f046a4cc436540678e4e428c36780950126019a068c26b0262094205cc0b910d502ce04a80030f8e1e3439386cf0132024c059886b01a204d44348873214645948a9886d1022061443c40d18f8e1c5411a80b9a5ee21a2059c82f0ba2000c3e387270dfe024c04b90a3051608d405980b901a210f4299883900b60ccc0c281b30bae1754282856b0459034637f85d1012e024c1458235019704d400140b98006015c47184f7119902ce00187c70c12036a033c81722ca22ba016c24f1eb222b48ab8a24802f220c44a80030122025404c8093012e005c43785d1045e1b4438087290f1e0a2c0598235026a165445d916522a6206403388c0802f22540018091002e08bc39480b3123622e407f82251181005e0018095012e00ac12788a701a204d2001c003053a20f2001c0031052024c04b8017057a1b4a00bc14d012a024c4269165105d003e44691531111000e00b800f00060a7404a8099012600b44468883102627ec44484c5041e072a016c02d002e003c14e80b911c6297c45d829f0f16455205cc0950126459405c86d111423d749d840b9812a026404982b0805b005c001882101aa206a00bc0950132005c36886cd1eba3d8c016800f0006207c44688e3028a48944504017801e000c04a80930172005c40f888d22ca238a05cc003053a025404988190256220a00bc003101a025404c8017005b454c28b84c711c1005e42687950e5e3d8c3208017012a024c04b860b22ca21fc76f8881066a252477a8886802f003c00180950132024c00b88f3104a239c8a987950dae04e200bc017005a02e40078a5f11e2025404c809322a61e5436b916513f500b605c800f053a025404c8093005a230406591530f2a1b5c8b2888281970a7445d402d8172003c81d810501be238408280df012a026404b860b22a613143ca8f63026e1b5c0658ef500590416431866f001e025404988e3020a14dc46c85cf1b6a2232082c00f22d222cc44681450559037e04a91ce805b218c04a8093005a037c8b2888681bf218c01688d481970cd445840b981721e4c06540b9801e000c05c881e8197000c40a829d10321fb496740b9812a026428c881c802f003c001829d002e2064412881f0196205200bc29d001e025404c8093002e23cc462820f0396131c4774017801e025404c801722aa1b347b19171111a238c0a292e71141005e007829d012a02640498883118245c43ca86d70255003e00780171122005c07880df13f5005e14e8095012605340bd8017117645940a286bc802f05340828863002e19a40bd80b9012a02648aa820f0da21b547ae874127620ddc1a092d7115e45a428f851d1be9041600b80f102f6053404a809303021c6c36a8104830303c49d88a5e802f05ec0a6800f053a23140c0801711ed06068aa86d11eba4ec4473417b801e05ec00b88f711ce137447740178172003c45a8335002e218a0bdc0f11146226c26e889e829b000c40640b9801e000c05c882501e2208440d800301ab137440e40b981aa025404980b901e227ec0bd8a5e8173003c04a809311ce02e439686d50273459444840b9801e02e206ac0d522aa1b3439290a301bf222426e888a81ab000c14e8095012604e440c400f80060a740a680d51032003c4cb88a701be22fa007c0d5053a053431f88b922ae173c3b4800e82f73614851416581fe22b20a6c86300060a7404a809301aa2064461866f0a6245a445381399106428c39686d50257459445d40d581aa040e4cb80fe81ab000c14e80d5102e22c4440861b02060d2c0954103812a024c457916524521b3206ac10301a904168b28a5e8207000c4068095012e460439787ef0e5a1b540499165259e226a06ac095012e222c30d8b2481a308d495640bf8132024c22b40178a624b42007d18f1105000e431829d03b2005c42a800f017e2e3c00180d10c82025404c8869110e22242e982b481a3003c05f8003109a18345c78641061e025404c91530f261f6c06885cf050103462e98846817f2164001883d002e215481d8093012e) (q (ReplayFast.packedGroup 6 0x23c31282890cd6180c15694670cc6198415a802d06563eec846900d01b646cc029830b03210ad606a9467046a1904312828901662c5403d8f5d056a45f45c942b5a8ce18940388972855b193490a85dd21310a2606a89490cc2233a143c9730aaa2852059c6250166298a0dbc5bb24620fa412c808f0c821f0438185b71785034e19b9466816702cc09a82350016034c06a8a3101e2183c15681e88167034c0058a310c52183c0d6862f0f9a1a1c05981b6842b0a243768aaa83d318bc3e68687036f051c6938a86828f515c0af85d11529034e06a80f10c521894307827301a6002c0d193e500b60c2c000823503d218bc3e38715028e252489482950b923a046de92f713e9051e31787c70e2a06dc320814715d107a602d910b0b6e0a1a0dbc62f0fee1f1c38a85cf053a2c0a0d6c5b50b6e16f483c8be88347180c331915c82fb173c0d640d38c4a298a05fcbfd004d019610a81b6801717540328fb30c5a02fc2e4907d02fa002c8bb858f044230e2005c66d00ca3ecc31680bf0b923d0c005907d0672034c1c582db03d248c42c7417d8346019205fc0bf00ca3ecc83e85d5242a034c7a1800b0cda0ce47f68d130b0e126c256835d07160b2c0f4923124e2474c2f640bfa42a01947d983390cda15742af904d244501be8998f15286101960be8065134602fc069866d00de41620bec17d0baa016a103c6170c264d3c27b8b5280cb02fc069813500ca48fc430877d1e623b6a0bec0bf01a63dac6018afb2459019633680bf026a05f410385dd06b64cdc06980651e8a0b82103c13502fa19b4069853d24a105f605f933725460ccc069862d1eb2157c0be8f4f1ea2181417987bb284a05c410340bf8cda180c15a813505860af4199835b1e9e0ae46ea8021017d0af615a80d3059a009415e9136859b0ad409a80d31efa40340aa42c39eb23eca15ec2b5026a08a42f442b9a01a2dca15acfb30c5218b415a858f238e172215ac66d1f663bbc199853701a60ad42c48f05247d0ad631483bb0c5a17242c842b18b6a41e459c42ad8b6a49c4042900d24610aa624c8666854b410c929429fa09a0b6c2af8df0853b4bdc7ee8b2a8537429c2c0429993ea13744fb4293a42a246a143ca13050e28e2145c4c7033d0a1e5358a27046a09cc97b87130e4a1c7c311819a8503518413585cd165a492a13cc33725a1093631286690e6609347c34277866e16a2138c5c10c4e4f72126c1171f1d08f678a94710b2d08c62d592670b2908b6807847482bf057c2f985f91f9908867a9935105e9081e0c9830c8007000c85e4203800642c2100c0031ae100c6001803083cf000c7d541db80063e7a0ecc00305a1075e0018fb483ab000c3ae41d180061d5200dc0030035064665081911225038e07189e883972d045ba848d104e3ea20dfc9fb219228920cfc7251ec6067c76b91588367129461641ad8cfe088403341a986664094194419796f609320c4c55f0b0d06160478a6709be29720b2c041239905265608981020b05146bf408f94ee04140b2808f1839020e11a8082811f023c0c289f90cd6052482a81ff00ae08d45b6812b010718bc3e387151fba269c0418b96829319ac8b4800b047a17540a48ecf0cd60cd4a33892306c6424c6898f86830b30740d1833913f206245c68f431916002c11a818483130ce46458057046a288c0c2c9c30303173c529416594ee023c53a410594ee023c0828a74829b0b4c63a41398b1e41e4934410594ee04144f089f9011e415409c85b524e2303c1dd8f0882732c342e88139026a08d47be814d0be6057a0a6c135046a174431787c70dfe0a1c12c9136827305ec9629457080647bc5a1410594ee27e4047810513f22abc2e8808f17f20a245908b4f045e19fa082ca77164229d4095813902ca262c08285d1029a05ee11a8056829b051ca2b871d0299059609a8235028e515c38e8677029b0a6432341479fba515c598413994ea04ac1998139129204d411a9457141d04e660e8a74825716dc2ea8a72820b2a644c08853028a2b02047d379004d020e0a282fd16da481203fc77d0885011e13b827f1ca100268998d61011e039407480fd0236046475d8e930272051c0b980830256062408280031c7237640f680690aee358402381c100fe1afc797850d1d7211ec22480090db61a8c1678c8680131d7c34c843300123642023c1ed21ba011c85b8eac8257023c0a38083027238e408c811b226636940958fd71ac236948a0869d0dbe3aec2bb878103e23af48688f2f1d5a0ffc72d414788ce04e675a808f02363aec09bc3f3004d04ae7498d61020b09cc13f9237201a395a047c08f011651bc0288ead1b4a04ac75e81051d6a0e4c0b984cf07da1cd471c4105811601446d2946f004a44cc7eb81051e7904ae04580250256433c75a412ba8de3ab4085c3ed004d041623c8ead1ac2123c2448eb91d7648bc1ca90270d2e1d1421a40ff8586027c85940df8b2247c42e440bf817e06e206dc0db017e18944b98a750cda180c53d894901920e2c95290310172298c00880710d7e0cac51440db8c4a4a2206ac6252515034e0788fb28197051c4fd40bf8c4a065a03dd2f700f60bf205ccaed13fd02ce11a805a81333f7451040979d7a166c7594095942a16dc50940938c3a4962048c3a72475019e25285cf19221642027c60b0c8d) (ReplayFast.packedGroup 6 0x328c240810d024e135c0eb41bf847232fc67a81bf05922f5a01fc641080e0fec7438e591c3a377c848803f04c609f461541c3855605cc2b7819302e2048411c81db080e0fec7208da91cb238740e18f2883b7076c65f8c95196633d426781c312d1076e03583ed19b233dc65e8c93198e32c411183970902043402481eb03b506fe0f782d6830b03c402641818e7a0be20b6c20d037d01e6299804d80f201040268a3482ab171c2c7404d93f2283c0c2834b0c7e183403c804d0166350417d85cf046a4fbc0aa824f14a505561b88acf161a2ae20a4c5b9004d0416174834b0d09023e1a3836880f301e453a8a0f146a27e411787e9259e007453b407993f201e42e88a75001629dc304897d045e283a03cc9e1009a00ac53a824f026a08d452989f91c7a288a039c5cd02aa0e7421f802500f2165202bc4a3004d01365078073030a27e4059804d020a023c33780571f122c342e88a99154e2b3c55c8184811f023c2e88ad0820b023c02681050cde29d2082c04d020a03640c0410580ae28d4082808f14e904167c489f914e6288c4b680d30309023e02b8a3513f2007453b863f011e04144ce8b63153213dc2e8802702f6379a082c9f9003a29dc05982e90ba241fc0a4408f80ae48544fc801d14ee18fc5b6808f06960d1c96f8b3109ee246c013816d216a200a047c08f0c5e487c963823525ee283a047c7c51dca4682039c05714690136538805700e627e40268a7112da041404784e514cd04161078215020a08245d3410585d60d1c6428685046a487c7258104842b083c51182eb068e034c6428685028a08d49f78c1e809b29c402b804d00e728c426e8bc8809b25b4507821514ee023c026825d13f2083c039871525ee08d49d885b9094e015c2758b0d0bde1744561425d93f2083c0398715276250f460f421592da283c02b8a3526260316062873880e71cec3d1837706820d2c53b808f25ae129c91c404d92da015c0268bd300e62f42026c215141e29d45908a71069618fc107804d25d1085653b801d14e908262738b9e80af010402b8a74820b0514610405793f2002c53b86110c7e0104590805714a6283c115917c80af04140058a7720fa015c103c5bd010749c41dd802680af184490a81310106015c404416d826a08d43fb85cf160a515c5ad4105820a17440058a770c7e0104590897d0f823d743b48209004e0854938921f074e0eec1db823502aa09641038ef325ee17944c6816d160908560058a770c7e04142e88041164249f2104c5bd09ee1fec5b14105801629dc60e863f15122a644c08ac105d251a408282090b7a471c01342098ba2173c55a4207933a2a6416c8b5a83d316dc1b441c7877a00420dbd36d228632920d6c3ff004d06ae2f083188323133c96541479bfe2dd2095c53904f104961a582e904ba0be206dd215066a00ac06840d5a42a0cd406840d38a2a0c7c3f740b38c1a082204ec60d0b9e31f4033409985e2406a02ec53b066e017204ac53b0356027419b823704de0c9c1528038803b00747d9405b93f6432c512401d803a016c33581fe80b703c43288095011e13dc00580f1012a02645b6805b0c5d0266078812a812b026404a864101662ab400e853901e201ec3fb921f24e23e842ea923f128a06b49f140b381321904270866b01661fdc2e785d101b62aca059c5b7016502662ea8fec812b034c00ec5d5003a03c43288b6d011e16f431784f701e2194404785bd012a002c02dca3123d22b0200ec01d012a182402d809915f208545a6934f0455026632084c5013249c42db89b9236a0e9c2aa8afe8133081c31787f70f8e174438a897a803b002c04a866b003a3bbc19f80f100f6015c1dd83d726923eba02dc09900b5006e475801a813316f41f482070016025411a84f703d228c200ec135046a002c04a80f1003a24a404c82670c8217cc57991ef1511026609a823501e2182432892710b7a16dc2ea83a7011e2a2c584898f0c82043a00ec09501e2194404c84e109ee023c320801d016717545354099801604d411a809501e218243288ab1028e49c42ea81b6812b175403d83bd0132035404a9145130a18bc05987c681ab02642ea805b046a01ec1de86170c5e1f1ca2b895d0167002c2ea866b0c5a0c2c02d921501e20e043158537225204c485c85c91db235846d281c71c2d026603d83bd001618b4335830b0baa016c90a80f10b6a0ac49388971050248c476c8297168d02562ea805b046a026438e87cf142618b430980950c5d026690a8fdd05fa0bdc4c982e7005b04c4016407b8c4a2c5406a80f10cd602cc03d8289024a002c04c81a303fe18ac57487d50e4a138456d8af115ce140c6c44099824a002c06a80f100f60a2405986290c1e24a488685b70fee190404c8af2824b189403d89fe81332c7c0928a8880f702cc06a866b00f6026406dcbfb1579026603d80d50cd602640ff80d3026a48fc29c823501e22bbc93894570cee057a04cc07b026a08d406a80b301e218a430786030ca22af41f4808f0c821384535801d005a026438e87cf1f35007609a8235003a19dc6f3899a80f7189406a80f1051218a4059866b01b617242c78591010a0e9c9188235201a07fc03d871b0ef649340a2897281b7035431280f118e202cc33580db0b2a16441d3841f0cc215fc29c828681b70354078865107d2))))) (q (q (q (ReplayFast.packedGroup 6 0x23c005856f01060034039804d137e256c103894680e70034005854300e613f401392c525062982039c4f30015003600584f313ea04d47b58235011e06d4053800d00e6497414785b502bd029e0418968801b14d40d7800c8107002c04185d12719020e00580a7257213f404140a7826a08d4005863f0c124ae493884f3074e27740878a4e811f002c27e802709e611542b7862d0c12007456c8a1f011e49c479b83bb045e45f4527408f803a002c2798a6509fa009c0bd837e801b0cdc0f290aa80170034005808f014e3d6406b40a7815a00340678455036a471c005813524ba029a056c08f001a02b407883390016182483e90f5026a013411a810d13d628044ae89f313da173c49d410d8c1223f417b8f5d210a259c50e8071149d03c6047800d0016035e4fd8a11144a29f411787e9042d02b6047800d128227ec512824f026a295411a8e3c811f035c04781c10159023e06b800d0016182404789fb10b6284453e863f045e45f40988a54811f0ccc005907d026a023c11a90f5009a03c450485cf021a285a078c22528ae21242da828081af003406b80cf0666002c3048c8b026a497411a80f1014e28044e9895d0c7e0b6449e92b904b206ac2da83410351029e11a80f125f204344f48975014e42348c68a64821b18fc086895f1bce282a086c609045e25f2078c9f314b2259c31f8de7149d033e006800b0c12033a06bc00d001618247ac80cf93f6278c5088a7d0c2e18fc11586ec811f002c4188941011e27d2056c02b001a002c407896f20fa25a4047c0d50502170c55e400d91320034047833d049e00ac09a823501ae14e484481a7185e09640568a0114b226ec51540ad815a27ac2888a02815b07a406789ed015a085a067c611258e4bda047c08f12ba257c11787e9003a4b3c4ba408f801a0074071808f019d038e4c381030981033e3048a01142e08bc8be8a6514b205142708293062628aa047c611019e27ac0718a03011e31948bc40e3a42a13ac1258131020608d47848a0924e2058a067c0cf08a9035e4fd8a11045e1fa400e92cf14f9003644c862d06161edc06b89d3001a1744304801d1da2280206bc2df0c1208bc00e80cf13d2038c2e88c6d0cfd033e11787e9259d030e15080cf054d02f6294804c81630b3c1a240ad8c2e1f9c3f487ef0e4e1c8c3a1933b033502ae1d5802680ab015414281ce80ab0a0c95a86d10daa3d743a082fd017a0de2023c05d046d00ee01089750aaa130c53740218c4a19bc0208f19024e00ec01a839f00423c2c02385390af651f40558018808f049c01081651e1600ec3128945006a41940b88193025651f2010c03b006a02c478c8041024e06240b880f1209e06e43f98021009a1904337906d28fa490400c8423004e011c3f985b5008235244ad925512c5011e5ae83f3190500ee0588127004219bc9bc803b209e062483683c124820154086403b8c4a035c2af9495007500fe92d81330c0d00ee06b8665024e00845f981651e164de4013804105be02c40b9803f0c4a15bc0c992cd088a252425883bd03a6030c0e081f5025a32041fd8c81015a1be401d804721be38c206bc1271e164de478c80410c4a19bc71080d70b060d8c29b8f53259a06fa096c9df09be2772093c03f0b2901fe0c7924e807f1fcc01086251ed63df42c6803f016202a4a128fdb27e100fe01f80210fe64de4013804105be16343378f891efa3dac0788fbd222a08e403f89490cea500c0dc908d07e20f4203fc7f31f7a008402082df26f2009c2c68f7d0cde3e2488a82391ed6007c07886250c9a3e842af817100b23c9c60b405983262f1c47f403f804203c4312805915f64c9a010c03f004203c4312866f091a049c2bd86650c9e45a414a85cd242a2ea4258807e824f19bc2c18537007e3c643128e21223601049bc9403049900fe01f80b18cde3e249bc91e0807f00fc05480210b1a1fca054cb7d084e009a01fc0211e321fcc13986250cde15bc8378fbd20da4fc42c385391ba23e249bc858d23c2009c2d58f150d4e01bc1de8173031a3e3c07e8041123243142e583eb175a07d405481c5007e02c473983ed1ce902c61f983ff1ce100fe03582b7007e0bfc69583ff1a6102a66c58966807f010c05490dd0d2e096c0ea4021804202c408a811d023203a407287f3272e171c08691e1216e00fa086c02727e219bc8368b7d1ea6394ca19817116ee064c5e38bce8163008415f804105c500860108a85054602c47d080c38abe3e2a058c021150a19bc5c080c3096602c40108a8501e2189433791690b2a08847a98ba08187008408f40b1804212c408f40219e320104010864d05422adc0618189016204342ae85868163010478c8ab70042030c0c48625292a2adc01085370a72374413880411e32030c05880191e321fcc6e88625290204b42e3802722321a82086c2c501f5030e29c85371ba2189408b86a90af638848438018807f4e8401387f30b4a2df2010c66f03fe2adc0788fa10abe157408680e7024e00fc013866f2726468c2af8f19008237440618021037f05c400c4127866a0d82086c0fb022e4fc201fc66f007e32242c4403f82ca2adc31283e91f4215743ac87f30b4e19bc0788ed9226605cc2af8f1904e601342b78b7d040a4ef408b8f8b01f6070c09d818b055608e401f8c99037e0fb467b8cbd1962) (ReplayFast.packedGroup 6 0x674320815f2596064409d889d2491026604a853902ea190458a87d51ec6013429d8099221e111c04f809b02a20ad204dc53b0a7205d43208b150f821c0c3ea8f63009a025404c910f085e112405084470bba176c33f8779247604ec0ef819d00f619240ee809b126e2afa050c295051e03bc2e6409f830227ea04cc4a514bd025629d813480b7190432c404d809a14e40ba853b00b608ac2a0823680b7173c324853f00f6199c1a08b150a7205d432080350c9a016c04a854111d2289410c89fa812b05d432080350c9a098c13c82191465016e32086470e3a1f5439280950a8223a402d80cb039e09d477f409584c628cc09682d30a01013629c81b502e900d601a8f59251500d651d804d0ba2040c0158295019e182c768803503a901761698cfc809b00ac0864035866e00d40d781750132193c023804d01421ba4053404d82ea06bc19b804d05ba197c9db4047859a0b6416e403580f600ac01a92150542499432e898b066e011c9cc832b065209b4137809f0872165407d805d016a0252023c2f1008e027e1dc83bf188d011e17882f313160cdc2ca80bb013e0c9c023409f866e519c2ca84390a760cb47ad81e5034212f201ac641162a00d405686470e3a1754015842f0b9a027c03d860504220bc417391010b9204141489328815b02b4422802b066e519c09082590c822c540ec832b0cba49940d981f514760534164810e83b30484015833728ce190458a825903b207d60e7814d11d1076658a86410fb61e4c0ce9003024d06ce0c481f5038504869498034815b00ac16f9399066e01eca33866d06b60ac499b4035806a00ac1448641066e519c58a807b00ea191c3ed853f0e3a1e4c99b8517033a0cb419782e70b9a176c32e92651d8a02b408789fb041206cc11c40ad873a4ca201ac02b0512190419b9467162a1f6c3c98517033a048401a802503423df40568591054632420d0c26f013e4104855859482432c54144833700ea14fc32087db0f26145c0ce807b013e0484190904b0cce19243744121962a0a2419b80750a7e19043ed87930a2e067403d933727320cac090903524c9048619b946700560a243208b150fb61e4c28b80750a7e07dc03d933704de027c12c81c1061e099401c812103421b2418e81270a82151c13e81cf03b231d218ec8e91dba28ca132c641162a1f0434380850b6a0c7c18e8264863f0a3c90d431d962a4952053c2770072197c05342c982fa09320fac1f50366096a158c2a92249026e04d91be853f09ac196404d835e05d4026426591d2159c1174251898613420ddc2b120fa0ce44a0825100f606ec1329215053d0ac60dd84ad0b0e15742488b9881db03dc07480ed162106ee15885c9029206ea06fccb901bd0946492825084cb19cc03d92150cce0b241af8eeb0b0d06ee83e8941050e19cc132818500f60c7c1918667266e0d7c0dd831d09264b24762432384ca19cc2af855d0672488c90a904c863f01ec4a083bc84cb41f419c894104a209944928b750932161a18ecdb31b72143c6c3431b9f9630ea14fc3390ce6157414f90cd07150a1e7ac8041017302e411241b9a44a0d2c96341b5850e06d42a081b8863301e416d804c81030fa4040428387d20a0a013c3c5004d0c5e1d48026862b0fec013431387fa009a188c407004d0c362058026860f0fe401343058812009a181c405004d0be6206802685eb0f2401342ef89ca009a172c50d0a790b8e286856c85c3143426641bb8a1a06ea026c52d00990b76297804c85b710f402642d9888201320d8c1b100990b5e2b0804c85a3147402642cf8a3601320d7c1af00990b36264804c84f7132c02641758a6a0132080c531009901a60808174805b4854016400380d2000a0bac175149504c690a81308303129411c4055847208ac110822f04f601542fc81808587282c26e8a10857b28cc537834b141900ee5328a1700762802031c063004d0ae63d583e0801b42740064281a42a0a0200bc20f00a9002e00580168173002c05c42b58016244a13dc00b04f5054e00581528563002c53f42ad80162c5a155c00b25490a9e0058ae4854b002c5d542a380162f82150c00b24c10a5e0058bb0852b002c7d6429380163c5a147c00b07b90a26005930e850f002c98c42858016208a141c00b0b7d09f600588f484f3002c5d14267801630c2131c00b163909760058c0684b7002c5af424d80162aea11cc00b161508de0058c0c845f002c5de422b80163042112c00b12e5088600589c0842f002c4e742158016260a104c00b15e9081e0058aea840b002c56e41f580162d220f4c00b16d1076e0058a7a83ab002c54141d380162b1a0e7c00b15a507160058ad48387002c5bc41bf8016304a0dcc00b186d06d60058c3c8357002c61441a980162e4a0d3c00b166d063e0058b9a8313002c54d417b801626c20b1c00b1351057e0058a288273002c4e841358016295a096c00b1599049e0058a6c821f002c546410d8016279a082c00b13fd040e0058a1481e3002c4e640d780162682067c00b14c5030600589c6815b0ee42ca40a78f220132047c1050ae64e12041d2f71fba0302039d2f71fba2a3a00ec6071b86092c1d28335049609ac6f6400d8e12009a005c00b09e6003400e8a64801b023c0068103001a023c005804d0a86370c1258ce30b6a13f409c8026801b)) (q (ReplayFast.packedGroup 6 0xbec50940cf8b22033600585c70193002c47280cd019e032467640cf80163c645a080cd23d6022a066ceb100160c54676810b1e323aa45a0946e81930c447bf8ea880772994537803b09ba29f201dc0c9001603342608155074e04ac01d40c9801603340648a59142e171c2e78591046a461450040cd94ca002c02080c914b202ac305866f1f122a040a480570b9e28f4066842f08a61dac3de8ee113d2038c3ed40cd801619bc7c4893517322dd42c340c980162994537939303e501c609880708187296c06180c9008228c452f894b141503260058a6526f20322065c041066a09ac2ee90628193296c06180c785de297a061c00b004229944fa8a0b00160104518834b0c1a18fc337827114c2478c55c80d31dca475c50f8ef501b2293a020c041001501f63d687371f461a5412480cd00f9030699e84b4817b3de499740bb946228cc26e8a368167095412980f520c102c61618a0c814b0294085831119e1029667783151d7d027e673831506223a847bf8e9e813b07cc5344095801604ac93284b48123336c1888e8c809f0f64a3c404d8e6602cc84d9124806b002c78c80411c7e0bbc33d402d9daa0c54682401d801618dc3138062802f03d47b9400b820a033c093800b09ba076a005c02d002e0074005804d238e063c0f98278805b075431f8017050e02546158102803b0074321809505d600b200ec017003a262c005401d806a007400b82872515007614b809502a5005e51d80b1020a183404a809d0176005c00e82970c8e1c7404840178176027406781050162025400b8139038a02bc6f382d3074e1904027809f037d005e05880bb012a0414067860d0c7e191c6f385810e861c1c14282150286086c00b82d31a8207bc146834d05360294101849d185902ee04a80b1020a033c11a8595074e02bc11240a3874e165204ec09d0162089204ec105019e02540a280af263e0e9c04e8581046a165204ec145001619040c282db00f211d405192b504ce02740f940b985b611ca058c035016102de16d8b99063102c651d815f020a0254081860d0c86191c38e87d50e4a1e9c39d8343230a3b7c91280b11a82012437d4017802e137407840ad828a094204fc2db0b9a0b1403c8595015a11d48ee8035044d027616d85cd00f20eec1169296802f051400b4095812a48541568131020a093c0af822500aa033a048cfdd013e0bf203ac2db124d01c6512805580aa01c403c40478a6e4a5416d89350b9a09a40238075037a0b3401c40758a6e09ec0d880bd095602dc7c54055a52a4c24038871305b61c942e6825904d245640ce8047808e0b7413d8038809b002c29b866b24a1002e005856f251500b605c8f688017076c082800b00aa0134149802d013a061202ac00b03b617540dd400b80ea002c0ed802d050e3f7c389871b0daa3d640c2802d0122089402a819f098e04b2048c221051608da02ac287030a0734112400b93f60a1c7ac800b00a901d6016809500ea043c10482d305be0c2c1028c6b288101d651d8095021a1834016864318e6270a02ac07b0192071a027c5f906360bda016c02d02be04d404a804f108a411c01a80c7020a0aac08180550c8206140ed91f7094a313a027c03505be01d404a830b18da31ac323871d020a013c08140758596211414a402d805a190403a8090809b01348444075820a183404a86470e3a01d2048c095040e00b403d80bb144a19ac0ff809f012102ee103860d005a06a4320817d034d00b60af9215005a092c2ea946105e20b6406f4099805a026412540b3a24a0aa470740a7998204dc65f409985b2412a00ec105066a09ac0618235003a07a451882fb035500760158105003a029c01682e70c060ef4082830b18a5007600e85cf026206fa00ed21500560414306833504d6173409880d128c2030c14080990b4608d465c801d05f60b647ae908504b502b603c82db08dd029e09c80d7016605ea050cc971b6e0c4c6d7409b80660bc47a882291b56503a02dc2f919d5015658a86470e3a013e05c9224809b28ec082804f009a02840e180d701420134027805b012a083c03d805503121924169821b01361d0429f921c80ab0a3c252825d028a0152050c04d012a013c02d84fb0c9201ec05086670682029c16981cf1a86074a053c43718ca4302050c04d00f6013c17282d7059e0b4430385cd0baa3fa4179909304ae05c416f82950616373a04dc6670682091a02dc04f012a0134050864305d6026ca34805a8143013c90a804d05ca0284a3084eb04960b6465c40a1809e0a9203ac1a30039013e0808a3b05120414027807b0202025403a8641162a0134323871d0122007404fc163028a063a00ec01d25c613aa048cb150c8219fc3bc86470e3a3da417e82e7046a00742ca8091031d01d60828095009a2c5408086410c8e1c7403d83bd0c9201d433383411a82013410a81d32762062203ac04d01920404320864d0a7e3c3403a842f0b9a09640a6824d042a074c1538db1015d013e08281010c820254026864d013e05ec060804f13861d0c39780a1042a337c06b40a1938608d45e580d6813f040404ec641162a02543ea8289033d026e10b809d044102662e7822e809b013429d80958b9e04d202dca5f013a0972026c175162a013404a8035125e016c0ea4095819e05d404a810501322c54026803503be) (q (ReplayFast.packedGroup 6 0x8c0178019209608a401980e5127e160c0168029193644bc798817b255e052c02c80908137002c0da407b803201f400e80e9006e0f840548065012a00cc01182291696039c25a809b0182005416d807b05c24c9a04dc64d013601e2032c0e901ce06042ef401d80fa03a49a8801d08ba01940c0892680cb00cc072806502d601dc10940658066008c00c935124ca055c072927e803b4d4401680e9006e01f41f080e50066047c058948108da06ec93f809f00ca007204fc1c5014900b6014801901d200dc03e83e1023a0454054858d02560cd498a402980fa00a200cc07d003200a60d18b40803303940198023005a059400c90610326055c00584b503023bf42da8029144a27ec321860d13c64954093402995c616d44ee89f5143e08542e88028803300b407281b900660064074803700fa0f8401680330046027c0588156813f02a403d9190805b0394073813901d200dc03e83e10066028405381710ad6027c0c98021005a04ec00e8575014902c612780b50256047a053c0a1096a008c01980e501ce04e403e8171013e06640c9817b030a055c77c8159016e00cc073803705c2480400a40a182fa03a401b807d07c2029c07280e7027203a401b807d07c212c49a880a0814f41b49a880a8813f01dc04f817f01b901f609a807c803305c400c40a585f2029a050c1ff0149023e0cc821280fb05dc01b80bd01ca01f40c880330046496c079807680fb18140bb81890c96068c07280e7006e01f499782c10b9a076c64e407d8c0a0624325864901d207840f18117016a4d2c79e80a8805b00b417c81371a01013607494a88083002c0c0807b006e00cc02682e12669008609e81df10ca29a200ec07d0192008403f80a1011e010400e817b0779023e050807d004205f4005906d1ca6023a050c02103b2028404ec09d14bd02860108ae305de296a047c0c900fa008403f80a9011e07640be801d0b0e3c7c09a8e44811f008403e8041019201fc05482112326249c07680a88083060401d808f01ae008457180a1024d0086058802101b206c492285868043040c01d80d700820084050c0a114d101162e78a54804300ec04780b1008a01f406484f509ba07ec0c58021194e330467980bb01c6341205dc4d50ae629a2058c0b100f9010602080ba809b0104026402180820af2005c02100150166020805882db01040b6421780822e7210ac04123ad08467c4800a841f01049ab41a580820692106c04104c1082e9ee800a82bb057400540e181c2002a00cc041003108265c7800a840f35d4005420580822e42101cb19001507fe0208c2e83eb239400541e9970e002a075c04101d507960208b7a83bf010410641dd808219ea0edc04106d90766827800a83ab41ec00541d38b26002a0e8c0411715073e020870e839b1abc00541c7808224b206ec04101b90716020820a8387010459a41bf80824f9a0ded3f3001506ee9f8800a83733c6400541b580824ea20d9c041126506c69d0800a835f4dfc00541ab808246720b2c165001506a60209354834f4acc00541a38fe6002a0d0c041235d067e9c0800a832f3d2c00541919e42002a0c7c041067d062631b800a830b18d400541818cd2002a0bec66f001505ee319800a82ef189c0054163808228120afc041132905560208b3c82a7010441f41518082225a0a7c041146105360208a2e829301044b14143808225e209ec04106cd04e60208364826b1704005412d8b8a002a095c04105bd049e0208a36824b010451c41218c72002a087c04113ad04360208b44820f0104593410580822862058c0c9008247b203bc0410611011600580d900ee10ac216839b0fe600ec06b8045001619bc0838586808b010405880450175040e9bc800a81b3171c005407d801600942e3800b00fa1fcc01d407d81ae023c6db8c5900fa367c2f0814e8143049450840458c3a06e2012c0c9014236dc06c8daf062a325c0128c8f031a35ec6c781ed1e2603f48998011225a367c0368c5901f63664157858d1b26011413f821f027a003c37381d081f7002c78980e70b82095206cc0a11b6e05dc012408b9e2603a485b4025801603240508db71b5a042c6d78633004a022c3d583a30742092c9938594811736b41888c97011603a40858f3d1b5d009606c8d9f014236dc6d68311192e44cc008810b1b5e16bc6cc8c59004a014c6c99117027903660208dad014236dc1888c97021636bc3ef802517223cf2050c0a1060e36ba050c94d060636b203ec00b008236dc07d862700fa028415f8e09192e0c142d98dac8143010403e8fef1722028485b858e80fb002c07d86270b3236dc2c882bf030e03647f58c971b36457c03e8f811b3101f6111807d050503ee020810301f62e444aa410380820afc70440fb847a01046db8c9701420c146d68b91213d023e0478a5f0016413c078408f808215bc06b8a310c1a282c047894f046a173c020800b14620d2c306863f1a824fbc56184eb008228c450f8a4f14c2034c3bb896881e3030c4b440ef81862662071c041032d037e0208a3281af0a6406b40d98082531a06bc9fb001609c44fe804113de002c82780cd13d6182c06b868913e5035e005866f20d903464f5834b019f01044f740cd81862622064c00b008203243728f19019a3aec0678235216a3b34000803b28f23ac42cd89fd1472) (ReplayFast.packedGroup 6 0x44cc09b81ad0072004c747906d041900e6011812b1e3a08347464037804604ac00240038d4e007c7be8f6b00a6000c01c402f805e00d606c8196805f00d4011812b01b20754017842f181d00d60118497214a0f9c7be81d2804700d40dc8001006e01048d98043004603dc23c820502de43840b88173026649d40ff8ce71c263a2c6d082af021200f40f381f709323a92011c04103ea06e4011816f01ea177a011c1f5037206fc027804d02e6010c01b8023006a000413981b903fe339c7458e7b055e042411180810d161bdc12f404f83ea06e4492404d808601048d98335053d010e02091b3006e06e40f281b51a76423c09e80ff1e8d0106047803783ea06e40df80370ab2008a01bc03700823c2c2c74041806e008c2c783bb03ea00dc2c78fd1032e00bc21780c9046a00d400081b900820964140813d02da15c45cc8097038e3a92020c197252600ba01bc0d9004706e40119133006e00140be8197046203840808a850d4e3ef407280e905c6161a01bcf1528e21652012c49b004900d60fa93e4806705f40024031826e042c18a80c91d1a3c2c66d402f800a00bc0dc8031006647ec6ff8036806706e4002802f001200c401980c9022211f401a8027006f3adc2e58014806b06e4002802f006a000403680171d6e172ca2d8e7f1d4a088c7ea8e152366375c7b884d7141900d6163802f04a900ce0138e908063001400484d3006205a40644031805e06e40a34009800a00bc0dc8009028e0322017c12d032100267478005037204442f28eb5025a169c5a0802700023acc03582af08fe15c452a81a900123abc22484471abe3a9c71a914d1e2607c401881c119d61b6484140098b96516c73e8ea103fa0aca002c023005e12d4064830d001200cc04580050aee4d62019c023005e12d4064830d001204dc0d68c231d4d00be0119133037200bc01b8033026e00d44a980c8806f3cbc2384035a26604dc085830701923ab47558e8d02363ef426984bd042e121c54284748067008c0178ea7035a0c0c06480091e3601446d18065288900be785946f019203a485b80050aee0272011c1f500460324012c02500c5008e0dc92430396008a016c04f23c100a60dc803a803b14fc2a481010039009e00b9198804b009409b801300b500960d682f919d1008e0118ceb06223a9a011c10b062a33a200cc00b144a278c093864324a900460a78a0b143e0854a204005826e38d2001c0590032046408d821d000a004402680031c9238cc0858e4326a216342228dbf1c51000e00880190236000c0168005004a0724026804300460164046817301ca41840198037005e412c03c8065004e01040f6812326da01a435c8ae321ad009e2c680fb1075004601b80e91e7a006408d80050226351c001830f005a009401980e5006e008c017904b00f201948308d3126da1ae436290811a7e01646b7810b1ad6163407d8233005206846b3400581ca0064089811b000600b48308033006e008c017904b00f201340028011004e04dc2bb8065030634b44fd8a5f03da51549b6402d806600640118157006a06d401040058066039400c811b000600dc011802f209601e400280270aee297c0a08065026e06b402c811300f64d442c68445011a03ec0ca8233030a49940168d79039225ba016c1ed010e06dc01681a11b0501ee6ef8da903da01a2013c0590032044c08c821d035a04dc7208e311a8a4d442c684451b7e389a002c03301ca006408d8003006e008c017904b00f2016410e83410042055c00281ad026e39046e28d8d02f203ec01340058066008c00c800301ca046c01b802f209601e402c8113023206b409b8577000901e600581bb0c9a50cc0d5400583de0d04019802300ca27ec52f81410042055c03c800500f603ec6d44021806e00bc0118276800b297c0f7807c8007016400c811302320394073821d006e008c09c8005001606e401a8ca90b4e02340b9818d0042000c01381ef035a04dc2bb806513f6297c03ec07900f636746cb837305fe043203dc1ef00d205145b28d591fee022203ccddf1a5a35e49a88445199d009e09b80651b8a349471640038032008c04681730226046c07e821d004a00a46e38e2f1a8e392403281f902460adc02181d7004e000a014c0190226046408d80291a9e356c69882ff06e6053c571810c8053006408d8025004602340b9802900cb07cc0634029808607240f780190232046c10e8029088a4d440208b650246000c35d83170dba022474d40419bca042c6f0402983de06dc6678dd315c60dcc0a740218032001402c803701ce32a407281390226046c0109351008200a2016c02d00ca01e409b8e3a80f315dc6674065826e369a016c1371ac500a603c80b8800b016409a8004804301ec761810b1d81001600c8023011a00b40c68033000a019407280e70272044c08d80e9006e0f84010906d037607649a894330052073c03d80251d8626dc760407b835a04dc75f402181ce03a407281390ad6008471f8ae3038500b600c8023011a046c07480e5006e00cc79e8171032a055c0ec856b0059019602c818503ea2d0202cc1a301d2039c2ef80e9006e3cf40e6403580fe06e2016c1b91f0600d40104029990604dc5ae401d82fa160a00cc01d0b2a01f400c801d01d200dc1f080a900ca2d2c0118033012a055c03d809b006e)))) (q (q (ReplayFast.packedGroup 6 0x18fc0b985b51a820034007895703e20d2c30e865526561f9c3f4820128a21c54391854d0de2489402f8e36801f0d2c2fd91e300d6087c3f387e90e2a1c8c3d492251c6e0124091823b00361b8c0258e78801b0d2c17492910f660c047af87e70fd201ac10f81ed0e2a1ea49128049024608ec00d86e30d6e3e8c0b0804b289d000e00680030076005c17d800f001a000c01d8017001216d409a89fd0252036c4e9400f93da20ac6a4800d000600ec00b834b0c7e002400080270b6a036409a89fd025217ec8f18f351572024c4e98243048a1f9c77282d5033a07ac3938ef51dbe27cc12c885f01ae3bf467c85cd07c6003c1de895d08c2320a00bc0cf02a6053c001803b0c7e00341748017005251a200bc003007618fc006801f029200240008017138600ac0824017819e19142e78017003d000e001801d001100a62e7801f029a01540988104803b053c005801d024d000e005800d001216d4001802d13f64bdc38c8687005225bc01785e70067216c52f85cf00e22952014c00b13f6080c0228028805f002c01689fb00060034004802f0b9e178c52a813111522892017c00b14be27ec05780d9035900b6001802d040600ba018c01d001100b6016802f80120074078402d80060034004802f006200b4001833d001600340048001004e27cc14e8a1d0e261c54392873b0c9e2f2c06c81351dbe163425a82b904b201bc05440318b9e00a400e89f4805f00ac0014029a30a0004012c6410045000e0058d49001204ac00180218fe2278a001c5b524aa0b4c631858d18de03641888003187d0036004800d00162844505801d81b22b8a006c03b0c7e003400485b5003a053c4ee85d11a924dba00ec03b001a0024305863f0b6a058c00ad25513a9003600a800c802f052477e814c802b18fc3208643007620dc50180cb047e0262006c9eb1a9200242da800d0076002c5088a0b106e03640ad921b0b9e2824101813112be0154501400d8ca2002409a8015037a003200ac00901b235242da8015049e02fc09f8a08802b002409a8651001b058c509895f01a603545014009806618fc2c88235002e002400680150ba2008400e89d4804300cc31f8591046a005c0108008801b002400b80330b2208d431f800d00430bec00e801f8c1a043c15d92f6801b003419b80170c1a00cc2c882350c7e058c00f89d50ba2409402e401f803a002200ac0f10c1a191c2c0871d25ee0012004c00d002e00cc2c882350c7e068c06d858f1ed6303c812808520a6403400a945b092603d40108331281e03c403a925d0012160200ec00d066a00da006c0170c1a00cc2c882350c7e003432389c30e3a4bdc501400d804a004c006833d01d6173c00e80170b2208d41278029003e0a72014c24f0061009600e80170066164411a863f004a174403987131dca2a5c32a40258c1a191c4e1871d25ee01cc6a08106803b0744019400d80660744019863f002e18342c8823501061c7432385d10e361dec00f8177001a00740129025034e051430383a725e100362c88235002e020c019863f001a183438e86470b9e1c4c77286550bea1874077802902be041c0aa815100a900a60d28684803f1c4c772803323c62b7c32a400d802e00cc2c882350346082c0bb860f001a00bc29c8101006a007c04187131dca1c5c8f18028806b003410581770346036a017c00d02fa005c0198591046a068c0de91690416183c00f817d01061c4c77292350e2d007e0d981dd037a020c0e7871b0ef64b0c056400d8b2208d40068017003e020c38e817d031e3bbc30680330c7e4974323401f8026005c2c8820b1ed6183c019819f0f5e14fc11a801f02760bf466e8712803f14e40be802e801b0034105817703460794857400d8b22004c10581771efa00348068241003e05f44958c9b286a19348d9908d005f0bb42c74009800a002417d8148803b050c17d8976801b014c030800c802f00d4067802f13f600cc105817713ea27ac3df81a30caa1fbc3a18ee5242a182c31f837513ee005c00e81bd01b625744f68ef50a26011c4f9402f9a9200d4019863f007200bc139803d0f4e1f5439087e70e4a195c8f187bf01be2b6c0cd8ae6807b173c01e81d513e500f6017856f0066035c25a824f15c60332017c035006618fc0174039806a00cc31f802f03460cd406d80378b22004c0d381cd01d60e6c01b8031847e069c0e6839b078200c465c4037a58a081a01ac0d10067068c01d403182ee04bc0c3819302ce00fa017cd492292033a016c0f901ee04e40d740298a9229aa000c1850001009e0bd8000804b030c4bf402382ea3bea00bc2d313a5004e03b8000801305140614005a8b227aa000c005006a001406c81f50372009400483c309a6004c0008027005207d4011809700663a42009c0250012134c26b81f50372095405980171bad00260028029002607540044013800a2b5c0094025805207d401181b914d6085c7498025005a3a3a012c1f50b364f940004005805200940024029804604aa012c013032e00a42bd802503d24ff40474029804604ac0fa8029006200bc17a803393ca0b4c092402f8046085a014c023002604ac0fa92430052085c7474029802607d49218eb3003a00a2012c0130af60572009c023002605dc0c8812d024204ac0194013819200bc02b80230256009401b819702fa) (ReplayFast.packedGroup 3 0x42da80cb0b2a0e9c05780072436056c05f820312dd003600080f114be00341278067149d003601280f0800f1904321802312c100166a48003001200042da803b0c7e00140a7816305d21874003810f01b21744a3481491ef60744932814d0156015c22d919a800f00ec00182350012058c2da80d9026a049400384eb03a1001e30e814f0caa1f9c38a93b10292093c0a685cf00ae23e2002c03b0c7e004c6a48003001200042da800d1416003c09a8a130c32478c3da87e71dca275438a8ef51412036c77e8005000d003e01d8d49046a074401d863f0b6a13ac00a400d807635241a5800d018a0dda006c34b05d2)) (q (ReplayFast.packedGroup 2 0x25ba003c5d100160082000c0051a92000c0048001000e03646a4800f0b6a00441048ae300310046005823515c625bc05180ae801f03c41048010800f352400280010256002c00485b5001e00c410a8a4f094a0364003400f825600242da8a55041e036402b8007896a234a000c009000608d4005800d01b2) (q (ReplayFast.packedGroup 1 0x3640f989f68003002406c80050002001c2e7800b1a92000c11a8009001a003c5718a54801f002400182351a9200140058001000e00341018ae30066) (ReplayFast.packedGroup 0 0x4800113ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33350 : (runProg 6 (evenMask 217) (s33350,get4 s33350 0) p33350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3999,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,Z5701,Z1830,Z1830⟩,⟨(R u121 Z2956 121),Z7326,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4259 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1089,(R (R Z5186 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u7 Z1990 7),Z6717,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,(R Z7650 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z5361 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2261 44),Z6866,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3530⟩,⟨⟨Z557,Z4929,Z557,Z557⟩,⟨Z1643,Z5509,Z1643,Z1643⟩,⟨(R (R Z2502 u80 80) u108 108),Z7060,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,(R Z5766 u106 106),Z1857,Z1857⟩,⟨(R u57 Z3033 57),Z7378,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4339 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),Z5227,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u56 Z2038 56),(R Z6754 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3382,(R Z7734 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z4806 u91 91),Z387,Z387⟩,⟨Z1484,(R Z5395 u90 90),Z1484,Z1484⟩,⟨Z2330,Z6895,Z2330,Z2330⟩,Z3574⟩,⟨⟨Z620,(R Z4964 u91 91),Z620,Z620⟩,⟨(R u65 Z1698 65),(R Z5552 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u55 55),(R Z7128 u28 28),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4142 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z5991 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7461 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z294,Z4439,Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5269 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z6788 u80 80),Z2083,Z2083⟩,⟨Z3430,Z7771,Z3430,Z3430⟩⟩,⟨⟨Z453,Z4848,Z453,Z453⟩,⟨Z1553,(R (R Z5434 u91 91) u107 107),Z1553,Z1553⟩,⟨Z2402,(R (R Z6936 u28 28) u80 80),Z2402,Z2402⟩,Z3618⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨(R Z1760 u106 106),(R Z5610 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 Z2694 114),(R (R Z7192 u28 28) u80 80),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4182 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1954,(R Z6325 u80 80),Z1954,Z1954⟩,⟨(R u119 Z3254 119),Z7581,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4555 u106 106) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5328 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2245 44),Z6832,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3475⟩,⟨⟨Z515,(R (R Z4907 u20 20) u84 84),Z515,Z515⟩,⟨Z1594,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1594,Z1594⟩,⟨Z2443,(R Z6999 u28 28),Z2443,Z2443⟩,Z3665⟩,⟨⟨(R Z701 u80 80),(R (R Z5065 u20 20) u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨(R u56 Z2891 56),Z7267,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4022,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,(R Z5716 u106 106),Z1834,Z1834⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7336,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z189,(R (R Z4275 u90 90) u106 106),Z189,Z189⟩,⟨(R Z1100 u30 30),(R Z5200 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),Z6725,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3341,Z7668,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5368 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2267 44),Z6881,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3545⟩,⟨⟨Z574,(R (R Z4942 u90 90) u106 106),Z574,Z574⟩,⟨(R Z1655 u80 80),Z5516,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z7072 u28 28) u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4123 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z5113 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u108 108),(R Z5788 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z3055 121),(R Z7406 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z268,Z4374,Z268,Z268⟩,⟨(R Z1128 u118 118),Z5247,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2052,Z6761,Z2052,Z2052⟩,⟨Z3388,(R Z7743 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),(R Z4816 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u125 125),(R Z5419 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2342 u125 125),Z6905,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3593⟩,⟨⟨Z629,Z4977,Z629,Z629⟩,⟨Z1713,Z5565,Z1713,Z1713⟩,⟨Z2647,Z7145,Z2647,Z2647⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4148 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z5133 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z6031,Z1928,Z1928⟩,⟨(R u126 Z3202 126),(R Z7469 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z298,(R Z4473 u106 106),Z298,Z298⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5276 u106 106),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u121 Z2126 121),Z6799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,Z7788,Z3446,Z3446⟩⟩,⟨⟨Z462,(R Z4861 u106 106),Z462,Z462⟩,⟨Z1558,(R Z5441 u91 91),Z1558,Z1558⟩,⟨Z2413,Z6952,Z2413,Z2413⟩,Z3633⟩,⟨⟨Z663,(R Z5022 u107 107),Z663,Z663⟩,⟨Z1773,(R Z5617 u107 107),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u120 120),Z7208,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z6411 u28 28),Z1963,Z1963⟩,⟨(R u126 Z3291 126),(R Z7591 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4594 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5332 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2249 44),(R Z6840 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3495⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1602 u91 91),(R (R Z5471 u91 91) u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2451,Z7009,Z2451,Z2451⟩,Z3675⟩,⟨⟨Z705,(R (R Z5072 u20 20) u84 84),Z705,Z705⟩,⟨Z1818,(R Z5667 u106 106),Z1818,Z1818⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z7276,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4055,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z777,(R (R (R Z5095 u20 20) u84 84) u91 91),Z777,Z777⟩,⟨(R u44 Z1838 44),Z5736,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z3019 57),Z7347,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z194,(R Z4311 u90 90),Z194,Z194⟩,⟨Z1104,(R Z5210 u91 91),Z1104,Z1104⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7694 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4763 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,(R (R Z5375 u90 90) u106 106),Z1461,Z1461⟩,⟨(R Z2316 u46 46),Z6887,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3550⟩,⟨⟨(R Z593 u80 80),(R Z4950 u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1659,(R Z5532 u106 106),Z1659,Z1659⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7079 u80 80),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5800 u107 107),Z1873,Z1873⟩,⟨Z3102,(R Z7437 u80 80),Z3102,Z3102⟩⟩,⟨⟨Z285,(R Z4387 u107 107),Z285,Z285⟩,⟨(R u7 Z1137 7),(R Z5258 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6771,Z2071,Z2071⟩,⟨Z3415,(R Z7749 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z424 65),(R Z4828 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),(R Z5423 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),Z6912,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3609⟩,⟨⟨Z638,Z4989,Z638,Z638⟩,⟨(R Z1736 u50 50),Z5586,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u119 Z2658 119),Z7158,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1940,Z6103,Z1940,Z1940⟩,⟨Z3211,Z7505,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z307 7),Z4506,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1196,Z5290,Z1196,Z1196⟩,⟨(R Z2161 u46 46),(R Z6808 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3454,Z7809,Z3454,Z3454⟩⟩,⟨⟨(R Z488 u106 106),(R Z4869 u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1571,(R Z5447 u91 91),Z1571,Z1571⟩,⟨Z2423,Z6973,Z2423,Z2423⟩,Z3642⟩,⟨⟨Z683,Z5056,Z683,Z683⟩,⟨Z1788,Z5625,Z1788,Z1788⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7241,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R Z5165 u20 20) u84 84),Z1070,Z1070⟩,⟨(R Z1973 u118 118),Z6513,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3303 126),Z7605,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4623,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R (R Z5343 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2253 44),Z6849,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3503⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4916 u20 20) u84 84),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1606,(R (R Z5476 u91 91) u107 107),Z1606,Z1606⟩,⟨(R u44 Z2459 44),Z7019,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R Z5673 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2936 57),(R Z7299 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z783,(R (R Z5102 u20 20) u84 84),Z783,Z783⟩,⟨Z1850,(R (R Z5759 u106 106) u107 107),Z1850,Z1850⟩,⟨(R u57 Z3029 57),Z7364,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4322 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R Z5214 u91 91),Z1110,Z1110⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6748,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3373,Z7705,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),(R Z4799 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R (R Z5383 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,(R Z6891 u28 28),Z2321,Z2321⟩,Z3568⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4956 u91 91) u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u1 Z1675 1),(R Z5544 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z7102,Z2613,Z2613⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4135 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),(R (R Z5122 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1900 117),Z5821,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7451 u28 28) u80 80),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z290,Z4427,Z290,Z290⟩,⟨(R u71 Z1158 71),Z5263,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),(R Z6782 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3424,(R Z7757 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R Z4839 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5430 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),Z6924,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3614⟩,⟨⟨Z647,Z4997,Z647,Z647⟩,⟨(R u114 Z1744 114),Z5597,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 Z2672 56),Z7170,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4163 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5147 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1949 u46 46),Z6151,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3235 u55 55) u64 64),Z7539,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4523,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R (R Z5316 u90 90) u91 91),Z1210,Z1210⟩,⟨Z2207,Z6821,Z2207,Z2207⟩,Z3469⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4887,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1582,(R (R Z5454 u91 91) u106 106),Z1582,Z1582⟩,⟨Z2430,Z6985,Z2430,Z2430⟩,Z3649⟩,⟨⟨Z695,(R (R Z5061 u20 20) u84 84),Z695,Z695⟩,⟨Z1792,Z5646,Z1792,Z1792⟩,⟨(R u119 (R u117 Z2864 117) 119),(R Z7255 u28 28),(R u119 (R u117 Z2864 117) 119),(R u119 (R u117 Z2864 117) 119)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4223,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1080,(R (R Z5173 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,⟨Z3319,Z7636,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4733 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5353 u90 90) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2257 44),Z6858,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3519⟩,⟨⟨(R u44 Z550 44),Z4924,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5492 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7046,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1826 44),Z5685,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u57 Z2944 57),Z7313,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z3978 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4002,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,(R Z5709 u106 106),Z1831,Z1831⟩,⟨(R u121 Z2957 121),Z7332,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z178,(R Z4263 u90 90),Z178,Z178⟩,⟨Z1092,(R (R Z5192 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u7 Z1992 7),Z6719,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3328,Z7654,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4755 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z5363 u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2262 44),Z6867,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3531⟩,⟨⟨(R u44 Z559 44),Z4935,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1650,(R Z5511 u106 106),Z1650,Z1650⟩,⟨(R (R Z2503 u80 80) u108 108),Z7061,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z5107 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,(R Z5767 u106 106),Z1860,Z1860⟩,⟨(R u57 Z3034 57),Z7383,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z247,(R Z4343 u91 91),Z247,Z247⟩,⟨(R Z1125 u118 118),Z5236,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u56 Z2042 56),Z6756,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3384,(R Z7736 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),(R Z4811 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,(R Z5396 u90 90),Z1485,Z1485⟩,⟨Z2334,Z6896,Z2334,Z2334⟩,Z3575⟩,⟨⟨Z621,(R Z4965 u91 91),Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z5557 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2644 119),(R Z7130 u28 28),(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4144 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R (R (R Z5129 u20 20) u84 84) u107 107),Z932,Z932⟩,⟨Z1919,Z6001,Z1919,Z1919⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7463 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z295,Z4443,Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z5270 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z6794,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3441,Z7777,Z3441,Z3441⟩⟩,⟨⟨Z456,(R Z4849 u106 106),Z456,Z456⟩,⟨Z1554,(R Z5435 u91 91),Z1554,Z1554⟩,⟨Z2404,(R Z6938 u80 80),Z2404,Z2404⟩,Z3619⟩,⟨⟨Z653,(R (R Z5012 u106 106) u107 107),Z653,Z653⟩,⟨Z1765,(R Z5612 u106 106),Z1765,Z1765⟩,⟨(R u114 Z2695 114),(R Z7193 u80 80),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3854⟩⟩,⟨⟨⟨Z87,(R (R Z4183 u20 20) u84 84),Z87,Z87⟩,⟨(R Z1049 u53 53),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1955,Z6359,Z1955,Z1955⟩,⟨(R u119 Z3255 119),(R Z7588 u28 28),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4559 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5329 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2246 44),Z6833,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3488⟩,⟨⟨Z518,(R (R Z4908 u20 20) u84 84),Z518,Z518⟩,⟨Z1595,(R (R Z5465 u91 91) u106 106),Z1595,Z1595⟩,⟨(R Z2448 u107 107),Z7002,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3670⟩,⟨⟨(R Z702 u80 80),(R (R Z5066 u20 20) u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1815 u107 107),(R (R Z5663 u106 106) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2894 56),Z7272,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z770,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z770,Z770⟩,⟨(R u44 Z1835 44),(R Z5720 u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7338,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4279 u90 90) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1101 u30 30),(R Z5203 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),Z6731,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,(R Z7688 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5371 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2268 44),Z6884,(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3546⟩,⟨⟨Z575,(R (R Z4943 u90 90) u107 107),Z575,Z575⟩,⟨(R Z1656 u80 80),Z5519,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2521 57),(R Z7074 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4125 u20 20) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z5114 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1869 u108 108),(R Z5789 u107 107),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z3069 u91 91) u107 107),(R (R Z7413 u28 28) u80 80),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z269,Z4375,Z269,Z269⟩,⟨Z1129,(R Z5248 u106 106),Z1129,Z1129⟩,⟨Z2058,Z6762,Z2058,Z2058⟩,⟨Z3390,(R Z7745 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),(R Z4817 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u125 125),(R Z5420 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2344 u125 125),Z6909,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3594⟩,⟨⟨Z631,Z4978,Z631,Z631⟩,⟨Z1723,Z5570,Z1723,Z1723⟩,⟨Z2649,Z7146,Z2649,Z2649⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R Z5136 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,(R Z6063 u28 28),Z1931,Z1931⟩,⟨(R u126 Z3203 126),(R Z7472 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4478 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5280 u107 107),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6800,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3449,Z7798,Z3449,Z3449⟩⟩,⟨⟨Z467,(R Z4866 u106 106),Z467,Z467⟩,⟨Z1560,(R Z5443 u91 91),Z1560,Z1560⟩,⟨Z2415,Z6959,Z2415,Z2415⟩,Z3635⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5024 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1779,(R Z5618 u107 107),Z1779,Z1779⟩,⟨(R u119 (R u117 Z2761 117) 119),(R Z7217 u28 28),(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4195 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1058 117),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,(R Z6493 u28 28),Z1965,Z1965⟩,⟨(R u126 Z3293 126),(R Z7592 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4614 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R Z5338 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2250 44),(R Z6841 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3498⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1603,(R (R Z5472 u91 91) u106 106),Z1603,Z1603⟩,⟨(R Z2452 u107 107),Z7011,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3677⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,(R Z5670 u106 106),Z1819,Z1819⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z7295 u80 80),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4059 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z779,(R (R (R Z5097 u20 20) u84 84) u91 91),Z779,Z779⟩,⟨Z1845,Z5752,Z1845,Z1845⟩,⟨(R u57 Z3020 57),(R Z7353 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4315 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5211 u91 91),Z1105,Z1105⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6740,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3357,(R Z7695 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4766 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),(R (R Z5377 u90 90) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),Z6888,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3563⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4952 u91 91),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u1 Z1663 1),Z5540,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7090,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z859 u113 113),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1893,(R Z5801 u107 107),Z1893,Z1893⟩,⟨Z3106,(R Z7439 u80 80),Z3106,Z3106⟩⟩,⟨⟨Z287,Z4391,Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5259 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,Z6772,Z2074,Z2074⟩,⟨Z3417,(R Z7751 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z427 65),(R Z4829 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),(R Z5424 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),Z6919,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3610⟩,⟨⟨Z641,Z4990,Z641,Z641⟩,⟨(R Z1738 u50 50),Z5587,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2663 u113 113),Z7161,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4158 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5140 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1945 u46 46),(R Z6131 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7515,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4510,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1197 56),Z5296,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2194 44),Z6810,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3455,Z7810,Z3455,Z3455⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4874 u107 107),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1574,(R Z5449 u91 91),Z1574,Z1574⟩,⟨Z2425,Z6975,Z2425,Z2425⟩,Z3644⟩,⟨⟨Z684,(R (R (R Z5057 u20 20) u84 84) u90 90),Z684,Z684⟩,⟨Z1789,Z5630,Z1789,Z1789⟩,⟨(R u62 Z2792 62),Z7243,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4215 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5167 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z1974 u118 118),Z6515,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3306 126),Z7607,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4647,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R Z5344 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2254 44),Z6851,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3505⟩,⟨⟨Z546,(R (R Z4919 u20 20) u84 84),Z546,Z546⟩,⟨Z1614,(R (R Z5479 u91 91) u107 107),Z1614,Z1614⟩,⟨(R u44 Z2461 44),Z7024,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3692⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1823 44),(R Z5678 u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2938 57),(R Z7300 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4083 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z784,(R (R Z5103 u20 20) u84 84),Z784,Z784⟩,⟨Z1851,(R (R Z5760 u106 106) u107 107),Z1851,Z1851⟩,⟨(R u57 Z3030 57),Z7365,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4331 u91 91) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R Z5220 u91 91),Z1113,Z1113⟩,⟨Z2030,(R Z6749 u80 80),Z2030,Z2030⟩,⟨Z3375,Z7707,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z367 71),(R Z4800 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1475,(R (R Z5385 u90 90) u107 107),Z1475,Z1475⟩,⟨Z2322,Z6892,Z2322,Z2322⟩,Z3569⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4957 u91 91) u107 107),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1689 65),(R Z5549 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z7113,Z2623,Z2623⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4138 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5125 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u117 Z1903 117),Z5837,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7454 u80 80),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z291,(R Z4431 u106 106),Z291,Z291⟩,⟨(R u71 Z1161 71),Z5266,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R (R Z6783 u28 28) u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3425,(R Z7761 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z440,(R Z4840 u107 107),Z440,Z440⟩,⟨(R u126 Z1542 126),(R Z5431 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),Z6925,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3615⟩,⟨⟨Z649,(R Z5002 u106 106),Z649,Z649⟩,⟨(R u114 Z1750 114),(R Z5598 u106 106),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2674,(R Z7173 u80 80),Z2674,Z2674⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4164 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1024,Z1024⟩,⟨(R Z1950 u46 46),Z6209,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u119 Z3245 119),Z7547,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R u7 Z315 7),Z4527,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1222,Z1222⟩,⟨Z2215,(R Z6829 u28 28),Z2215,Z2215⟩,Z3470⟩,⟨⟨Z493,(R (R Z4904 u20 20) u84 84),Z493,Z493⟩,⟨Z1583,(R Z5456 u91 91),Z1583,Z1583⟩,⟨Z2431,Z6987,Z2431,Z2431⟩,Z3651⟩,⟨⟨Z696,(R (R Z5062 u20 20) u84 84),Z696,Z696⟩,⟨Z1794,Z5652,Z1794,Z1794⟩,⟨(R u119 (R u117 Z2865 117) 119),Z7258,(R u119 (R u117 Z2865 117) 119),(R u119 (R u117 Z2865 117) 119)⟩,Z3876⟩⟩,⟨⟨⟨Z163,Z4227,Z163,Z163⟩,⟨Z1082,(R (R Z5176 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6714,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,(R Z7643 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z333 71),(R Z4741 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1312 u28 28),(R (R Z5354 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2258 44),Z6860,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3521⟩,⟨⟨Z551,Z4925,Z551,Z551⟩,⟨Z1633,(R Z5493 u91 91),Z1633,Z1633⟩,⟨Z2482,Z7048,Z2482,Z2482⟩,Z3713⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1827 44),Z5686,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2946 57),Z7314,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4010 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1832 44),(R Z5712 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2963 121),Z7334,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z185,(R Z4267 u90 90),Z185,Z185⟩,⟨Z1095,(R Z5196 u90 90),Z1095,Z1095⟩,⟨(R u7 Z1995 7),Z6720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3333,Z7657,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4756 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R Z5365 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2264 44),Z6875,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3533⟩,⟨⟨(R u44 Z561 44),(R (R Z4937 u90 90) u91 91),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1653 u80 80),(R Z5512 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2504 u80 80),Z7063,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4119,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z828 1),(R (R Z5108 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1863,(R Z5772 u106 106),Z1863,Z1863⟩,⟨(R u121 Z3045 121),Z7385,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z263,(R Z4367 u91 91),Z263,Z263⟩,⟨(R Z1126 u118 118),(R Z5237 u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u56 Z2044 56),Z6757,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3385,(R Z7738 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),(R Z4812 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R Z5417 u90 90),Z1487,Z1487⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,Z3589⟩,⟨⟨Z625,Z4966,Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z5558 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 Z2645 119),(R Z7135 u28 28),(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4146 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z5130 u20 20) u84 84),Z935,Z935⟩,⟨Z1924,Z6017,Z1924,Z1924⟩,⟨(R u62 Z3181 62),(R Z7465 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z296,Z4467,Z296,Z296⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5272 u106 106),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2089 57),Z6795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3443,Z7779,Z3443,Z3443⟩⟩,⟨⟨Z459,(R (R Z4859 u106 106) u107 107),Z459,Z459⟩,⟨Z1555,(R Z5436 u91 91),Z1555,Z1555⟩,⟨Z2407,(R Z6939 u80 80),Z2407,Z2407⟩,Z3620⟩,⟨⟨Z654,(R Z5014 u106 106),Z654,Z654⟩,⟨Z1766,(R Z5615 u106 106),Z1766,Z1766⟩,⟨Z2700,(R Z7195 u80 80),Z2700,Z2700⟩,Z3858⟩⟩,⟨⟨⟨Z88,(R (R Z4186 u20 20) u84 84),Z88,Z88⟩,⟨(R u117 Z1053 117),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,(R Z6363 u28 28),Z1957,Z1957⟩,⟨(R u119 Z3257 119),(R Z7589 u28 28),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4562 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5330 u90 90) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2247 44),Z6836,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3489⟩,⟨⟨Z519,(R (R Z4909 u20 20) u84 84),Z519,Z519⟩,⟨(R Z1600 u91 91),(R (R Z5466 u91 91) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2449 u107 107),Z7003,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3671⟩,⟨⟨Z703,(R (R Z5068 u20 20) u84 84),Z703,Z703⟩,⟨(R Z1816 u107 107),(R Z5664 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2897 56),Z7273,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4051 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z771,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z771,Z771⟩,⟨(R u44 Z1836 44),(R Z5723 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7340,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4283 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1102 u30 30),(R Z5206 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6732,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3352,(R Z7689 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4760 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,Z3547⟩,⟨⟨Z580,(R Z4944 u90 90),Z580,Z580⟩,⟨(R Z1657 u80 80),Z5524,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u114 Z2602 114),(R Z7075 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z5115 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1870 u108 108),(R Z5791 u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3071,(R Z7416 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z270,Z4379,Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z5249 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R Z6764 u80 80),Z2061,Z2061⟩,⟨Z3412,(R Z7746 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z421 65),Z4825,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u125 125),(R (R Z5421 u91 91) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2345 u125 125),Z6910,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3595⟩,⟨⟨Z632,Z4979,Z632,Z632⟩,⟨Z1734,Z5571,Z1734,Z1734⟩,⟨(R u119 Z2656 119),Z7147,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R (R Z5137 u20 20) u84 84),Z943,Z943⟩,⟨Z1934,Z6081,Z1934,Z1934⟩,⟨(R u126 Z3209 126),(R Z7474 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4483,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1184,(R Z5283 u107 107),Z1184,Z1184⟩,⟨(R (R Z2131 u106 106) u107 107),Z6806,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3451,Z7800,Z3451,Z3451⟩⟩,⟨⟨Z477,(R Z4867 u106 106),Z477,Z477⟩,⟨Z1562,(R (R Z5444 u91 91) u106 106),Z1562,Z1562⟩,⟨Z2418,(R Z6961 u28 28),Z2418,Z2418⟩,Z3637⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5027 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1782,(R Z5623 u107 107),Z1782,Z1782⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7220,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4199,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,(R Z6495 u28 28),Z1968,Z1968⟩,⟨(R u126 Z3294 126),(R Z7594 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4618 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),(R Z5339 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2251 44),(R Z6843 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3500⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4913 u20 20) u84 84),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1604 u91 91),(R (R Z5473 u91 91) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2453 u107 107),Z7016,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1820 44),(R Z5671 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R Z7297 u28 28) u80 80),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4063 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,(R (R (R Z5100 u20 20) u84 84) u91 91),Z780,Z780⟩,⟨Z1847,(R (R Z5753 u106 106) u107 107),Z1847,Z1847⟩,⟨(R u57 Z3021 57),(R Z7359 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4319 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R (R Z5212 u91 91) u106 106),Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z6741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,Z7698,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4767 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1470 u30 30),(R (R Z5380 u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),Z6889,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3564⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4953 u91 91),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u1 Z1666 1),(R (R Z5542 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7097 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z5119 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1894 u53 53),(R Z5810 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3115,(R (R Z7446 u28 28) u80 80),Z3115,Z3115⟩⟩,⟨⟨Z288,Z4419,Z288,Z288⟩,⟨(R u7 Z1143 7),Z5260,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),Z6773,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3420,(R Z7752 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z428 65),Z4836,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1535 126),(R Z5426 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),Z6920,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3611⟩,⟨⟨Z644,Z4991,Z644,Z644⟩,⟨Z1739,(R Z5588 u106 106),Z1739,Z1739⟩,⟨Z2666,Z7164,Z2666,Z2666⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4159 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5141 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1947,Z6145,Z1947,Z1947⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7522 u28 28),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4515 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1202 56),Z5312,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u44 Z2196 44),Z6811,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3456,Z7824,Z3456,Z3456⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4875 u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1578,(R Z5452 u91 91),Z1578,Z1578⟩,⟨Z2426,Z6976,Z2426,Z2426⟩,Z3645⟩,⟨⟨Z686,(R (R (R Z5058 u20 20) u84 84) u91 91),Z686,Z686⟩,⟨Z1790,Z5636,Z1790,Z1790⟩,⟨(R u119 (R u117 Z2862 117) 119),(R Z7250 u28 28),(R u119 (R u117 Z2862 117) 119),(R u119 (R u117 Z2862 117) 119)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4218 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5170 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z1975 u118 118),(R Z6551 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3315 u120 120),Z7613,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4665,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5350 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2255 44),Z6856,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3506⟩,⟨⟨Z547,(R (R Z4920 u20 20) u84 84),Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5480 u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z7038 u80 80),Z2463,Z2463⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R Z5679 u107 107),Z1824,Z1824⟩,⟨(R u57 Z2941 57),(R Z7301 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4087 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R Z5104 u20 20) u84 84),Z811,Z811⟩,⟨Z1854,(R Z5761 u106 106),Z1854,Z1854⟩,⟨(R u57 Z3031 57),Z7370,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4334 u91 91) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5224,Z1114,Z1114⟩,⟨(R u56 Z2033 56),Z6750,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3376,Z7713,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4803 u91 91) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1476,(R (R Z5388 u90 90) u107 107),Z1476,Z1476⟩,⟨Z2323,Z6893,Z2323,Z2323⟩,Z3570⟩,⟨⟨Z599,(R Z4958 u91 91),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5550 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,Z7121,Z2629,Z2629⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4139 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z897 114),(R (R Z5126 u20 20) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u117 Z1905 117),Z5852,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7456 u80 80),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z292,(R Z4434 u107 107),Z292,Z292⟩,⟨(R u71 Z1163 71),Z5267,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),(R Z6785 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3427,(R Z7766 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z446,Z4842,Z446,Z446⟩,⟨(R u126 Z1546 126),(R Z5432 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2396 u106 106),Z6926,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3616⟩,⟨⟨Z650,(R Z5003 u107 107),Z650,Z650⟩,⟨(R u114 Z1754 114),Z5606,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u56 Z2683 56),Z7179,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4171 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1044,Z1044⟩,⟨Z1951,Z6245,Z1951,Z1951⟩,⟨(R u119 Z3246 119),(R Z7568 u28 28),(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨(R u7 Z316 7),Z4551,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R (R Z5325 u90 90) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2243 44),Z6830,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3471⟩,⟨⟨Z503,(R (R (R Z4905 u20 20) u84 84) u90 90),Z503,Z503⟩,⟨Z1588,(R Z5457 u91 91),Z1588,Z1588⟩,⟨Z2435,(R Z6992 u28 28),Z2435,Z2435⟩,Z3661⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1797,(R Z5653 u106 106),Z1797,Z1797⟩,⟨(R u119 (R u117 Z2866 117) 119),Z7262,(R u119 (R u117 Z2866 117) 119),(R u119 (R u117 Z2866 117) 119)⟩,Z3877⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4251,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1083,(R (R Z5177 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u7 Z1984 7),Z6715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,(R Z7645 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z334,(R Z4742 u107 107),Z334,Z334⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5355 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2259 44),Z6861,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3524⟩,⟨⟨(R u44 Z553 44),Z4926,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1637,(R Z5502 u91 91),Z1637,Z1637⟩,⟨Z2488,Z7056,Z2488,Z2488⟩,Z3715⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,Z5691,Z1828,Z1828⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4014 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1833 44),(R Z5715 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7335,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4271 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5198 u90 90) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),Z6724,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,Z7660,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4757 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1439,(R Z5366 u90 90),Z1439,Z1439⟩,⟨(R u44 Z2266 44),Z6876,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3534⟩,⟨⟨(R u44 Z564 44),(R Z4941 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1654,Z5514,Z1654,Z1654⟩,⟨(R (R Z2505 u80 80) u108 108),Z7066,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4122 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z5110 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u108 108),(R Z5782 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z3046 121),(R Z7404 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z267,Z4371,Z267,Z267⟩,⟨(R Z1127 u118 118),Z5239,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u56 Z2047 56),Z6759,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3386,(R Z7741 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z4813,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R Z5418 u91 91),Z1490,Z1490⟩,⟨Z2339,Z6899,Z2339,Z2339⟩,Z3591⟩,⟨⟨Z628,Z4971,Z628,Z628⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u119 Z2646 119),Z7138,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4147 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R Z5131 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z6029,Z1925,Z1925⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7468 u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z297,Z4469,Z297,Z297⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5275 u106 106),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u57 Z2095 57),Z6798,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3445,Z7780,Z3445,Z3445⟩⟩,⟨⟨Z461,(R Z4860 u106 106),Z461,Z461⟩,⟨Z1557,(R Z5438 u91 91),Z1557,Z1557⟩,⟨Z2412,(R Z6941 u80 80),Z2412,Z2412⟩,Z3632⟩,⟨⟨Z657,(R Z5019 u106 106),Z657,Z657⟩,⟨Z1771,(R Z5616 u106 106),Z1771,Z1771⟩,⟨(R u114 Z2706 114),(R Z7197 u80 80),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4187 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1054,Z1054⟩,⟨Z1961,(R Z6409 u28 28),Z1961,Z1961⟩,⟨(R Z3260 u125 125),(R Z7590 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4587 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5331 u90 90) u107 107),Z1235,Z1235⟩,⟨(R u44 Z2248 44),(R Z6839 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3491⟩,⟨⟨Z520,(R (R Z4910 u20 20) u84 84),Z520,Z520⟩,⟨(R Z1601 u91 91),(R (R Z5468 u91 91) u106 106),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2450 u107 107),Z7004,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3672⟩,⟨⟨(R Z704 u80 80),(R (R Z5071 u20 20) u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1817 u107 107),(R Z5665 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z7275,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4052 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R (R (R Z5094 u20 20) u84 84) u91 91),Z774,Z774⟩,⟨Z1837,Z5730,Z1837,Z1837⟩,⟨Z3018,Z7346,Z3018,Z3018⟩⟩,⟨⟨(R Z192 u84 84),(R Z4296 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1103,(R Z5208 u91 91),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z6733 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R Z7690 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4761 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R (R Z5374 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2310,(R Z6886 u80 80),Z2310,Z2310⟩,Z3548⟩,⟨⟨Z586,(R Z4947 u90 90),Z586,Z586⟩,⟨(R Z1658 u80 80),Z5531,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7077 u80 80),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z5116 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5794 u107 107),Z1871,Z1871⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7418 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z271,(R Z4383 u106 106),Z271,Z271⟩,⟨(R u7 Z1135 7),Z5250,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z6768,Z2067,Z2067⟩,⟨Z3413,(R Z7748 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z422 65),Z4826,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1498 u125 125),(R (R Z5422 u91 91) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2346 u125 125),Z6911,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3596⟩,⟨⟨Z635,(R Z4982 u107 107),Z635,Z635⟩,⟨(R Z1735 u50 50),Z5580,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u119 Z2657 119),Z7153,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1937,Z6083,Z1937,Z1937⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7491 u28 28),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4486,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 Z1191 56),Z5287,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2151 44),Z6807,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3452,Z7801,Z3452,Z3452⟩⟩,⟨⟨(R Z487 u90 90),(R Z4868 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1566,(R Z5446 u91 91),Z1566,Z1566⟩,⟨Z2422,Z6966,Z2422,Z2422⟩,Z3641⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5040,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1787,(R Z5624 u107 107),Z1787,Z1787⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7238 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u118 118),Z6503,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3302 126),(R Z7595 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4619 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5340 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2252 44),Z6848,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3501⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4914 u20 20) u84 84),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1605 u91 91),(R (R Z5474 u91 91) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2454,Z7017,Z2454,Z2454⟩,Z3690⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,(R Z5672 u107 107),Z1821,Z1821⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7298 u80 80),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4067,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z782,(R (R (R Z5101 u20 20) u84 84) u91 91),Z782,Z782⟩,⟨Z1848,(R (R Z5754 u106 106) u107 107),Z1848,Z1848⟩,⟨(R u57 Z3022 57),(R Z7360 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4320 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z5213 u91 91) u107 107),Z1108,Z1108⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6743,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3372,Z7699,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),Z4779,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1471 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),Z6890,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3566⟩,⟨⟨(R Z596 u108 108),(R Z4955 u91 91),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1672 1),(R Z5543 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7100,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R (R Z5120 u20 20) u84 84),Z869,Z869⟩,⟨(R Z1897 u53 53),(R Z5816 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7450 u28 28) u80 80),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z289,Z4423,Z289,Z289⟩,⟨(R u7 Z1146 7),Z5261,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,(R Z6779 u80 80),Z2078,Z2078⟩,⟨Z3422,(R Z7756 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),Z4837,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1536 126),(R Z5429 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),(R Z6922 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613⟩,⟨⟨Z646,(R Z4992 u106 106),Z646,Z646⟩,⟨(R u114 Z1741 114),(R Z5589 u107 107),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u56 Z2671 56),Z7165,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4162 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u91 91),(R (R Z5146 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1948 u46 46),Z6149,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7529 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4519 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),(R (R Z5313 u90 90) u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2198 44),Z6818,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3458,Z7825,Z3458,Z3458⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4876,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1581,(R Z5453 u91 91),Z1581,Z1581⟩,⟨Z2427,Z6979,Z2427,Z2427⟩,Z3647⟩,⟨⟨Z687,(R (R Z5060 u20 20) u84 84),Z687,Z687⟩,⟨Z1791,Z5637,Z1791,Z1791⟩,⟨(R u119 (R u117 Z2863 117) 119),(R Z7254 u28 28),(R u119 (R u117 Z2863 117) 119),(R u119 (R u117 Z2863 117) 119)⟩,Z3874⟩⟩,⟨⟨⟨Z141,(R Z4219 u107 107),Z141,Z141⟩,⟨Z1079,(R (R Z5171 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z1976 u118 118),Z6677,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3318,Z7616,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),Z4671,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5352 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2256 44),Z6857,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3517⟩,⟨⟨Z548,(R Z4922 u91 91),Z548,Z548⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5489 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2472 44),(R Z7043 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3708⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z5680,Z1825,Z1825⟩,⟨(R u57 Z2943 57),(R Z7302 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4091,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1856,(R Z5763 u106 106),Z1856,Z1856⟩,⟨(R u57 Z3032 57),Z7377,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4335 u91 91) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R Z5226 u107 107),Z1119,Z1119⟩,⟨(R u56 Z2036 56),Z6753,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3380,(R Z7733 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4804 u91 91) u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1481,(R Z5392 u90 90),Z1481,Z1481⟩,⟨Z2325,Z6894,Z2325,Z2325⟩,Z3572⟩,⟨⟨Z609,(R Z4961 u91 91),Z609,Z609⟩,⟨(R u65 Z1694 65),(R Z5551 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u55 55),Z7123,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4140 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z909 114),(R (R Z5127 u20 20) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u117 Z1909 117),Z5987,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7458 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z293,(R Z4435 u107 107),Z293,Z293⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5268 u106 106) u107 107),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z2082 u120 120),(R Z6786 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3428,Z7769,Z3428,Z3428⟩⟩,⟨⟨Z452,Z4847,Z452,Z452⟩,⟨(R Z1547 u90 90),(R (R Z5433 u91 91) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2401,Z6927,Z2401,Z2401⟩,Z3617⟩,⟨⟨Z651,Z5005,Z651,Z651⟩,⟨(R u114 Z1757 114),(R (R Z5608 u106 106) u107 107),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R Z2690 u20 20) u50 50),Z7181,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4172 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1952,Z6273,Z1952,Z1952⟩,⟨Z3247,(R Z7578 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4554 u106 106) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5326 u90 90) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2244 44),Z6831,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3472⟩,⟨⟨Z514,(R (R (R Z4906 u20 20) u84 84) u91 91),Z514,Z514⟩,⟨Z1589,(R Z5462 u91 91),Z1589,Z1589⟩,⟨Z2437,(R Z6994 u28 28),Z2437,Z2437⟩,Z3663⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1813 u107 107),Z5658,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u119 Z2876 119) u120 120),Z7265,(R (R u119 Z2876 119) u120 120),(R (R u119 Z2876 119) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4255 u90 90) u91 91),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1088,(R (R Z5185 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z6716 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3325,(R Z7649 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4751 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z5358 u90 90),Z1358,Z1358⟩,⟨(R u44 Z2260 44),Z6864,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3528⟩,⟨⟨(R u44 Z555 44),(R Z4927 u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1641,(R Z5508 u91 91),Z1641,Z1641⟩,⟨(R Z2501 u108 108),(R Z7058 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3716⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1829 44),Z5692,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2948 57),Z7325,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33350 ok33350)
