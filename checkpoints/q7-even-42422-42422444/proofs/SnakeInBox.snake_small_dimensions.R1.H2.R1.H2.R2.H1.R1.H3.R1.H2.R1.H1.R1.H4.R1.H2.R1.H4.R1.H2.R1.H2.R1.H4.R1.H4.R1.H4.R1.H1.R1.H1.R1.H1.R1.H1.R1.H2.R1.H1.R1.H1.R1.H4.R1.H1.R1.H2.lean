import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13690896395) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 15302492214) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989769868) (lf 7305541231908302716936) (lf 990906280989769868) (lf 990906280989769868)) (lf 1720444884563640382)) (node (node (lf 684626317392527492) (lf 105563585773596) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 15704162376) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275530) (lf 7453160222693544607756) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440925)) (node (node (lf 14027202705) (lf 15033172022) (lf 14027202705) (lf 14027202705)) (node (lf 12685107357) (lf 1130517864806744072) (lf 12685107357) (lf 12685107357)) (node (lf 1099005867797004452) (lf 828753601236353050) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359067)) (node (node (lf 6862900449933387776138) (lf 16644915320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953868501719538221060) (lf 1130514568285077542) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 860209) (lf 15033524320))) (node (node (node (lf 1138823) (lf 123151745466379) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 864793387868880954) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085556881) (lf 8191102041038283653128) (lf 123709085556881) (lf 123709085556881)) (lf 17249018081)) (node (node (lf 1206973497100812292) (lf 1144000075715231772) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 106114751783085) (lf 126457528238166) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853197) (lf 7305676342096147333132) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 46731190542357) (lf 12885606464) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117039) (lf 1130517865075179532) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108608413863) (lf 1071957877524906022) (lf 128108608413863) (lf 128108608413863)) (lf 3252619)) (node (node (lf 10537312397) (lf 11543429204) (lf 10537312397) (lf 10537312397)) (node (lf 98531217821735768159698950) (lf 1130531061228175402) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056419) (lf 119858310889483))) (node (node (node (lf 1409392645) (lf 9150287705672744402968) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 9371927876426256826426) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531270608053633044) (lf 7674701293364533772296) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227913)) (node (node (lf 253969) (lf 12483657786) (lf 253969) (lf 253969)) (node (lf 169328347856916) (lf 125359358738518) (lf 169328347856916) (lf 169328347856916)) (node (lf 140202833862875) (lf 8191264172823892541452) (lf 140202833862875) (lf 140202833862875)) (lf 3244351)) (node (node (lf 84023517438318590189256710) (lf 1671252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575613) (lf 1130512368188047382) (lf 12953575613) (lf 12953575613)) (node (lf 136355080093924) (lf 891817192172601406) (lf 136355080093924) (lf 136355080093924)) (lf 94568200732683)) (node (node (lf 1826975) (lf 136347495596084) (lf 1826975) (lf 1826975)) (node (lf 57729796874309) (lf 138003608961118) (lf 57729796874309) (lf 57729796874309)) (lf 7986798647) (lf 9060286518))) (node (node (node (lf 73735) (lf 1008889885857742872) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1053962172457762880) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839069209) (lf 6124985642184786214924) (lf 5839069209) (lf 5839069209)) (lf 3178773)) (node (node (lf 1187857) (lf 1671220) (lf 1187857) (lf 1187857)) (node (lf 1414164371814629418) (lf 1130485978969063432) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305041) (lf 1044936278552674324) (lf 15101305041) (lf 15101305041)) (lf 3260743)) (node (node (lf 12416393365) (lf 1867862) (lf 12416393365) (lf 12416393365)) (node (lf 5033730115) (lf 138001058660388) (lf 5033730115) (lf 5033730115)) (node (lf 8523735087) (lf 7674728344649111994430) (lf 8523735087) (lf 8523735087)) (lf 128653329661963)) (node (node (lf 12953297041) (lf 112163071459382) (lf 12953297041) (lf 12953297041)) (node (lf 129207314784459) (lf 1130517868967493702) (lf 129207314784459) (lf 129207314784459)) (lf 2056427) (lf 128655343173643)))) (node (node (node (node (lf 155659) (lf 15302492171) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 139646433132598) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 7305577260705321746440) (lf 5436465223) (lf 5436465223)) (lf 141304358887615)) (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 15704178760) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287405265141786) (lf 7305604284502109274124) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227941)) (node (node (lf 1812127763) (lf 16643981366) (lf 1812127763) (lf 1812127763)) (node (lf 864795044787617948) (lf 1130531058946473992) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029942616135) (lf 7305703376888051138596) (lf 61029942616135) (lf 61029942616135)) (lf 3211615)) (node (node (lf 8043618172539877081226) (lf 102266124582966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311429) (lf 1103509463195516966) (lf 125907840311429) (lf 125907840311429)) (lf 974899) (lf 1916939))) (node (node (node (lf 1204363) (lf 1008926169741606923) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 1026926280639512634) (lf 95668720124038) (lf 95668720124038)) (node (lf 123159329734800) (lf 828759097586614280) (lf 123159329734800) (lf 123159329734800)) (lf 3162371)) (node (node (lf 112710479126669) (lf 112160655605788) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318457409680) (lf 128657894506592) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832738461) (lf 8781415867995595816972) (lf 14832738461) (lf 14832738461)) (lf 3473717)) (node (node (lf 83418980840614172431630340) (lf 15705047104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864796144299262110) (lf 1130496974890811412) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266394310) (lf 7305793449980110340134) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3449251)) (node (node (lf 14832345229) (lf 15705342124) (lf 14832345229) (lf 14832345229)) (node (lf 126457193447558) (lf 1103490772168654896) (lf 126457193447558) (lf 126457193447558)) (lf 1859763) (lf 3624304651))) (node (node (node (lf 4630683653) (lf 10201235480) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 1144042960695836730) (lf 129205167022243) (lf 129205167022243)) (node (lf 7986667591) (lf 8191237149027105013768) (lf 7986667591) (lf 7986667591)) (lf 3178765)) (node (node (lf 647215) (lf 1409108) (lf 647215) (lf 647215)) (node (lf 65424633159703) (lf 139653278580822) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269373598) (lf 8781695091172493295628) (lf 123160269373598) (lf 123160269373598)) (lf 3408193)) (node (node (lf 83573018345606) (lf 16644669560) (lf 83573018345606) (lf 83573018345606)) (node (lf 141300197744817) (lf 1130534358420930582) (lf 141300197744817) (lf 141300197744817)) (node (lf 16644907236) (lf 936856486981271620) (lf 16644907236) (lf 16644907236)) (lf 10469212171)) (node (node (lf 12819095703) (lf 864793387331960886) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 1130512370872401982) (lf 57729259970569) (lf 57729259970569)) (lf 17114783975) (lf 119852807667723))) (node (node (node (lf 1122439) (lf 1008889885857841176) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 1035953271506518080) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510256153) (lf 7010429357724455305228) (lf 6510256153) (lf 6510256153)) (lf 3162391)) (node (node (lf 3288473609) (lf 15033172020) (lf 3288473609) (lf 3288473609)) (node (lf 11584834533905444192282) (lf 1130494775062216712) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504023779) (lf 7674728321559367811092) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 50031738724379) (lf 15705260122) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1130525563267301412) (lf 13356277955) (lf 13356277955)) (node (lf 140203773485231) (lf 8781541996272953114686) (lf 140203773485231) (lf 140203773485231)) (lf 1138742)) (node (node (lf 15101075609) (lf 1008911876090232886) (lf 15101075609) (lf 15101075609)) (node (lf 1053962173263995018) (lf 1130531063107223622) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 2056413) (lf 1144016569262653498)))) (node (node (node (node (lf 548883) (lf 5772050443) (lf 548883) (lf 548883)) (node (lf 160531180961796) (lf 1008926169741606966) (lf 160531180961796) (lf 160531180961796)) (node (lf 6375989323) (lf 7305586267904576503816) (lf 6375989323) (lf 6375989323)) (lf 140203773386943)) (node (node (lf 614411) (lf 139648446742556) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 128657893621832) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 6272640659568023879692) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 14161191059) (lf 12482936890) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 1130485979237498892) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 828759099599880230) (lf 61029808136231) (lf 61029808136231)) (lf 3490145)) (node (node (lf 156132597514252) (lf 102266124812346) (lf 156132597514252) (lf 156132597514252)) (node (lf 1026932878448541828) (lf 1130500274902138922) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056437) (lf 11543150603))) (node (node (node (lf 1597587) (lf 128657893621771) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 1144016568389795898) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 882806691161735176) (lf 6107603027) (lf 6107603027)) (lf 3252619)) (node (node (lf 112711552835717) (lf 1008892084881113116) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 136347495612500) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 7305766414088694906892) (lf 69825498701911) (lf 69825498701911)) (lf 3408183)) (node (node (lf 702645114753925252) (lf 704584) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1144019871287591070) (lf 1130488178931875862) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9076870068535266164902) (lf 7674737340853250474026) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 4228112411) (lf 1035930175722176564) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1130517867491098672) (lf 40136939708425) (lf 40136939708425)) (lf 2007269) (lf 5637570571))) (node (node (node (lf 13221568645) (lf 1035922482496585752) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 105558888218688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510272597) (lf 8191246156226359771144) (lf 6510272597) (lf 6510272597)) (lf 3293453)) (node (node (lf 1302673) (lf 1867948) (lf 1302673) (lf 1302673)) (node (lf 136902151184537) (lf 9371981937213971415130) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 828753600833699860) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 13745439023113) (lf 15033172052) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559217) (lf 1130512368456482842) (lf 12953559217) (lf 12953559217)) (node (lf 129207851638955) (lf 999907981276201030) (lf 129207851638955) (lf 129207851638955)) (lf 837755296490422283)) (node (node (lf 12953313437) (lf 102260353220662) (lf 12953313437) (lf 12953313437)) (node (lf 7047028745) (lf 1130534361105285182) (lf 7047028745) (lf 7047028745)) (lf 141303956300009) (lf 864793387331960843))) (node (node (node (lf 1122313) (lf 1008889885857857560) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1144042961098489920) (lf 1433647) (lf 1433647)) (node (lf 8120967241) (lf 7674512144379207122956) (lf 8120967241) (lf 8120967241)) (lf 3293463)) (node (node (lf 1187981) (lf 16643981364) (lf 1187981) (lf 1187981)) (node (lf 105015911211163) (lf 138001058430984) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 828753600967917590) (lf 15772475619) (lf 15772475619)) (lf 3211601)) (node (node (lf 85232590957989897410068490) (lf 15705309280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 1130496976098770982) (lf 13624729795) (lf 13624729795)) (node (lf 139654017663150) (lf 8560181070686570725444) (lf 139654017663150) (lf 139654017663150)) (lf 1138760)) (node (node (lf 1008911880251736208) (lf 1144019866924613686) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 114912724082829) (lf 1130534361910591562) (lf 114912724082829) (lf 114912724082829)) (lf 2007261) (lf 981890277923356683)))) (node (node (node (node (lf 1138821) (lf 136348502523988) (lf 1138821) (lf 1138821)) (node (lf 125355869642914) (lf 139653278580790) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 7305649318299359805448) (lf 7449862223) (lf 7449862223)) (lf 9445881521099197104318)) (node (node (lf 1663115) (lf 1035913683047710748) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 139653681233992) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029675162) (lf 8191102043237306908684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195179)) (node (node (lf 14161240211) (lf 139650460008506) (lf 14161240211) (lf 14161240211)) (node (lf 96114251527134608588390430) (lf 1130507969470382092) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135805726957799) (lf 909828290939273254) (lf 135805726957799) (lf 135805726957799)) (lf 3309935)) (node (node (lf 10537361549) (lf 13691617352) (lf 10537361549) (lf 10537361549)) (node (lf 98530627489893313900199942) (lf 1130512369530224682) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056439) (lf 13691617291))) (node (node (node (lf 872488965) (lf 136354743804024) (lf 872488965) (lf 872488965)) (node (lf 1342104577880973322) (lf 981886979388653626) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14698569923) (lf 1044936277747367944) (lf 14698569923) (lf 14698569923)) (lf 3449251)) (node (node (lf 7527046280383705464964) (lf 1053968767111708700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 136354743648340) (lf 12550824099) (lf 12550824099)) (node (lf 69825364418639) (lf 7674737324360576057356) (lf 69825364418639) (lf 69825364418639)) (lf 3440955)) (node (node (lf 85772108734596) (lf 15435874376) (lf 85772108734596) (lf 85772108734596)) (node (lf 175926223028272) (lf 138001058545686) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274569) (lf 7305793455477668479024) (lf 7047274569) (lf 7047274569)) (lf 3506559)) (node (node (lf 6375858207) (lf 119852807815220) (lf 6375858207) (lf 6375858207)) (node (lf 7047028807) (lf 138001461477438) (lf 7047028807) (lf 7047028807)) (lf 8121147447) (lf 139646432870411))) (node (node (node (lf 11074183301) (lf 1053944577587101720) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 105558888316992) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510272585) (lf 8560289124092278980616) (lf 6510272585) (lf 6510272585)) (lf 3244303)) (node (node (lf 1302663) (lf 17047060606) (lf 1302663) (lf 1302663)) (node (lf 16644513944) (lf 1053968771675111520) (lf 16644513944) (lf 16644513944)) (node (lf 15101321437) (lf 7674638249566820237332) (lf 15101321437) (lf 15101321437)) (lf 3342661)) (node (node (lf 10268893333) (lf 16643981396) (lf 10268893333) (lf 10268893333)) (node (lf 17248559281) (lf 1103473179177041956) (lf 17248559281) (lf 17248559281)) (node (lf 1126029114627145898) (lf 1044949475108126800) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 85767678558219)) (node (node (lf 15101075615) (lf 128655343173686) (lf 15101075615) (lf 15101075615)) (node (lf 1486237360290619402) (lf 1103509465208782916) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1153058410315284664) (lf 102260353220619))) (node (node (node (lf 9740205138888510980100) (lf 11544002588) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 136353133035592) (lf 7449485359) (lf 7449485359)) (node (lf 12691792315561036808216) (lf 5682272791614206427148) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3244315)) (node (node (lf 11879456905) (lf 589878) (lf 11879456905) (lf 11879456905)) (node (lf 9224218816401005428890) (lf 1103490769484300296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772442787) (lf 7305766419586253045782) (lf 15772442787) (lf 15772442787)) (lf 3539285)) (node (node (lf 120407060603027) (lf 16644866168) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 138001058676774) (lf 15235375299) (lf 15235375299)) (node (lf 909393) (lf 8560226107782356140102) (lf 909393) (lf 909393)) (lf 704523)) (node (node (lf 2885984291) (lf 15704064054) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 1130534362313244752) (lf 114912724033677) (lf 114912724033677)) (lf 2089087) (lf 9060401224))))) (node (node (node (node (node (lf 155653) (lf 13690912779) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 15705145398) (lf 15235063971) (lf 15235063971)) (node (lf 990904631520952460) (lf 5534689829625983565832) (lf 990904631520952460) (lf 990904631520952460)) (lf 1720444884563509310)) (node (node (lf 79174032212100) (lf 10469572636) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 136347495596104) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275482) (lf 8781325796003048243212) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490077)) (node (node (lf 1204243) (lf 1867830) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 1103503963624030216) (lf 12953559213) (lf 12953559213)) (node (lf 1099004218327990436) (lf 7305793443383040573466) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835)) (node (node (lf 8043492070650799079562) (lf 17047568510) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459212463387459588) (lf 1103496269055787046) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 663601) (lf 1867915))) (node (node (node (lf 1204359) (lf 15704178699) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 864793388674187322) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15034097868) (lf 6494019600652427411464) (lf 15034097868) (lf 15034097868)) (lf 17249018049)) (node (node (lf 1206980094371930122) (lf 7084387479601361141788) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 106114751766673) (lf 136353133035606) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853149) (lf 7453250294686092181516) (lf 14832853149) (lf 14832853149)) (lf 3375413)) (node (node (lf 46732801155093) (lf 119859653066816) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117023) (lf 1130525561656688652) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526599) (lf 7305766428382346068006) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 12684861589) (lf 126455380754516) (lf 12684861589) (lf 12684861589)) (node (lf 13356253318) (lf 1130534359763107882) (lf 13356253318) (lf 13356253318)) (lf 2056403) (lf 123156845821963))) (node (node (node (lf 2483134469) (lf 10200973336) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 1144039662160953402) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151175) (lf 8191210127429340741640) (lf 5839151175) (lf 5839151175)) (lf 3260681)) (node (node (lf 385041) (lf 12886310976) (lf 385041) (lf 385041)) (node (lf 169328347742228) (lf 128657893621846) (lf 169328347742228) (lf 169328347742228)) (node (lf 140202833862815) (lf 8560199054298754662412) (lf 140202833862815) (lf 140202833862815)) (lf 3277119)) (node (node (lf 84023517546408279781031942) (lf 15034056800) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389105) (lf 1130514567211335702) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638249700) (lf 1044939579503476798) (lf 15638249700) (lf 15638249700)) (lf 83571943997464)) (node (node (lf 10671579287) (lf 136347495612468) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 134705745166440) (lf 44535120437257) (lf 44535120437257)) (lf 7986667575) (lf 5637586955))) (node (node (node (lf 188423) (lf 1116976278525247512) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 9371927879724791709760) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120885273) (lf 6272559594774731063308) (lf 8120885273) (lf 8120885273)) (lf 3195157)) (node (node (lf 1140957193) (lf 688180) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629402) (lf 1130488177992351752) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821457) (lf 1071957876316946452) (lf 17248821457) (lf 17248821457)) (lf 3293511)) (node (node (lf 12416393353) (lf 15435874390) (lf 12416393353) (lf 12416393353)) (node (lf 5033746499) (lf 1103490771363348516) (lf 5033746499) (lf 5033746499)) (node (lf 13503584176538181550126) (lf 7674737351848366751806) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1144000075715018763)) (node (node (lf 15100780689) (lf 105558753935414) (lf 15100780689) (lf 15100780689)) (node (lf 129207314768067) (lf 1103503967784779846) (lf 129207314768067) (lf 129207314768067)) (lf 2056411) (lf 128655343837242)))) (node (node (node (node (lf 286731) (lf 15705145355) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 119852807929910) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 7674512142180183867400) (lf 6376005711) (lf 6376005711)) (lf 141304358756543)) (node (node (lf 106507) (lf 15302098972) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 136347495612488) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350219) (lf 7453178237092054122508) (lf 122610379350219) (lf 122610379350219)) (lf 3162407)) (node (node (lf 10134659219) (lf 17046683702) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1130534357481406472) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 936849888569327652) (lf 61029942616103) (lf 61029942616103)) (lf 3277151)) (node (node (lf 1286173) (lf 11543429174) (lf 1286173) (lf 1286173)) (node (lf 125358017388738) (lf 1130531060959739942) (lf 125358017388738) (lf 125358017388738)) (lf 679987) (lf 1917067))) (node (node (node (lf 1335435) (lf 125358956036107) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1053947878403735610) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15034097808) (lf 7305703361494888349704) (lf 15034097808) (lf 15034097808)) (lf 3187075)) (node (node (lf 112711552868493) (lf 85767679016988) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995960976) (lf 1144050658485190776) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826911) (lf 7305703363693911605260) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 86321931657363) (lf 139650862661696) (lf 86321931657363) (lf 86321931657363)) (node (lf 1144019871287689390) (lf 1103478675661520916) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9076870068535266394278) (lf 7674737338654227218470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539321)) (node (node (lf 8117414155484147122316) (lf 102258474139700) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 1130512369932877872) (lf 44535120453701) (lf 44535120453701)) (lf 1728691) (lf 102258474123275))) (node (node (node (lf 9463472261) (lf 10201251864) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 9372062984415078187066) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839052823) (lf 8560172030501967134728) (lf 5839052823) (lf 5839052823)) (lf 3195149)) (node (node (lf 81605370723245044590002182) (lf 1409110) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 1026943874973302874) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144037465621479582) (lf 828744804740546580) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3440961)) (node (node (lf 86871620378758) (lf 17047322750) (lf 86871620378758) (lf 86871620378758)) (node (lf 17248559295) (lf 1130494776270176282) (lf 17248559295) (lf 17248559295)) (node (lf 131407411962059) (lf 1044942878038360132) (lf 131407411962059) (lf 131407411962059)) (lf 94568469200907)) (node (node (lf 14966579351) (lf 102259413696566) (lf 14966579351) (lf 14966579351)) (node (lf 7047094345) (lf 1130514569895690302) (lf 7047094345) (lf 7047094345)) (lf 139654621749478) (lf 123151745204235))) (node (node (node (lf 1237127) (lf 128653061685272) (lf 1237127) (lf 1237127)) (node (lf 846773498580123788) (lf 128658162843712) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8120868937) (lf 7231790286609372577804) (lf 8120868937) (lf 8120868937)) (lf 3211543)) (node (node (lf 5435957257) (lf 1867828) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559963) (lf 1130496974085505032) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772459235) (lf 7674737328758622568468) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 50031738740763) (lf 136354072559706) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1103509463061299236) (lf 13624713411) (lf 13624713411)) (node (lf 140203773452463) (lf 8781695118660283990078) (lf 140203773452463) (lf 140203773452463)) (lf 12885426187)) (node (node (lf 15101075601) (lf 125357210992694) (lf 15101075601) (lf 15101075601)) (node (lf 8634058123378647646346) (lf 1130534361642156102) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056381) (lf 112163071459339)))) (node (node (node (node (lf 548899) (lf 119852807913483) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 1035947767908483126) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 7674521149379438624776) (lf 7449731147) (lf 7449731147)) (lf 9445881521099734106334)) (node (node (lf 1155211) (lf 94568469413916) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 1117015860944044104) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (node (lf 34638576148527) (lf 1130494775330652172) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777123) (lf 855785095410728998) (lf 131407277777123) (lf 131407277777123)) (lf 3514795)) (node (node (lf 1279038238836817932) (lf 981886984891613242) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125358017388676) (lf 138001058709546) (lf 125358017388676) (lf 125358017388676)) (lf 2007267) (lf 11543166987))) (node (node (node (lf 1597603) (lf 1117015861950873696) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 112162668970042) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 891813890416492552) (lf 6107619411) (lf 6107619411)) (lf 3293443)) (node (node (lf 112711552966797) (lf 1116978477548617756) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 139646433149012) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451415) (lf 7453340366678639755276) (lf 69825364451415) (lf 69825364451415)) (lf 3424567)) (node (node (lf 85772108734610) (lf 14630469704) (lf 85772108734610) (lf 85772108734610)) (node (lf 1144019321196232862) (lf 1130494776001740822) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870067985174806694) (lf 882806693846089776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359103)) (node (node (lf 6375596059) (lf 105557948629044) (lf 6375596059) (lf 6375596059)) (node (lf 5436416071) (lf 1130525564072607792) (lf 5436416071) (lf 5436416071)) (lf 2023543) (lf 5771788299))) (node (node (node (lf 10000375941) (lf 1116987275789402136) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 1144019866924679232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167561) (lf 8560181037701221892104) (lf 5839167561) (lf 5839167561)) (lf 3326221)) (node (node (lf 1433745) (lf 15436447846) (lf 1433745) (lf 1433745)) (node (lf 12886417560) (lf 1144042962843320410) (lf 12886417560) (lf 12886417560)) (node (lf 6510338129) (lf 7674593213570546450452) (lf 6510338129) (lf 6510338129)) (lf 3178821)) (node (node (lf 1677910037) (lf 1867860) (lf 1677910037) (lf 1677910037)) (node (lf 12953526449) (lf 1130514567479771162) (lf 12953526449) (lf 12953526449)) (node (lf 1126030764498763978) (lf 1044943977549987910) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 864776894657298443)) (node (node (lf 15100797085) (lf 981886979388424246) (lf 15100797085) (lf 15100797085)) (node (lf 1663051) (lf 1103490773510832196) (lf 1663051) (lf 1663051)) (lf 141303956299961) (lf 102263641669690))) (node (node (node (lf 40133852209157) (lf 128653061701656) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719403) (lf 9372062987713613070400) (lf 3288719403) (lf 3288719403)) (node (lf 6510157849) (lf 8191020978444014092300) (lf 6510157849) (lf 6510157849)) (lf 3326231)) (node (node (lf 11879456909) (lf 17046683700) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029098) (lf 1130507969201946632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 102815008792731) (lf 136354475212896) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161600707) (lf 1103478676869480486) (lf 14161600707) (lf 14161600707)) (node (lf 139654017630382) (lf 8560226106682844512324) (lf 139654017630382) (lf 139654017630382)) (lf 1106004)) (node (node (lf 1008911880251703440) (lf 13690798134) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 121509793849541) (lf 1130525566220091472) (lf 121509793849541) (lf 121509793849541)) (lf 2007229) (lf 1008911876090232843)))) (node (node (node (node (lf 1204357) (lf 139646433132555) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 128658296324150) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 7674584199774221926408) (lf 1712209) (lf 1712209)) (lf 17249067257)) (node (node (lf 1155085) (lf 1116978477548339228) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 126457528238164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224371956933029609626) (lf 8560036924712169029644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 12885491776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405487) (lf 1103490769752735756) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777095) (lf 936849888703545382) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)) (node (node (lf 12684861595) (lf 11543412808) (lf 12684861595) (lf 12684861595)) (node (lf 98531217785703672605851654) (lf 1130514568553513002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023651) (lf 11543412747))) (node (node (node (lf 1409359877) (lf 139653278580747) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 1144016568389910586) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 1071957875511640072) (lf 14698569875) (lf 14698569875)) (lf 3482023)) (node (node (lf 7527046286980976582794) (lf 1144042958682570780) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 125358956036182) (lf 12550824083) (lf 12550824083)) (node (lf 105784551419033653416149022) (lf 8191246158425383026700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506491)) (node (node (lf 1237015) (lf 1917000) (lf 1237015) (lf 1237015)) (node (lf 21475369022) (lf 1130507970141470742) (lf 21475369022) (lf 21475369022)) (node (lf 8121032777) (lf 7674737344151785357360) (lf 8121032777) (lf 8121032777)) (lf 3539327)) (node (node (lf 1302683) (lf 126450682888244) (lf 1302683) (lf 1302683)) (node (lf 4899528713) (lf 138001998348358) (lf 4899528713) (lf 4899528713)) (lf 8523800679) (lf 102258474139659))) (node (node (node (lf 13221666949) (lf 9371783742546483036184) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1144019866924777536) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120967255) (lf 5534689831825006821388) (lf 8120967255) (lf 8120967255)) (lf 3260687)) (node (node (lf 1433735) (lf 442420) (lf 1433735) (lf 1433735)) (node (lf 136352328261784) (lf 136355147186296) (lf 136352328261784) (lf 136352328261784)) (node (lf 141302345490641) (lf 891813891221798932) (lf 141302345490641) (lf 141302345490641)) (lf 3162439)) (node (node (lf 10268893321) (lf 17046683732) (lf 10268893321) (lf 10268893321)) (node (lf 9445602264933595545776) (lf 1130496975964553252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9224444022773874507946) (lf 1071971072872398928) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 981870486713761803)) (node (node (lf 10537345169) (lf 1116994970222805046) (lf 10537345169) (lf 10537345169)) (node (lf 12175256455500754599946) (lf 1130534361507938372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1121531563521933496) (lf 981886979388424203))) (node (node (node (lf 9740205143286557491204) (lf 10469408796) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154468903) (lf 5772050504) (lf 3154468903) (lf 3154468903)) (node (lf 12691900401952093700120) (lf 6272568601973985820684) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3293467)) (node (node (lf 14026940553) (lf 1671222) (lf 14026940553) (lf 14026940553)) (node (lf 9224227823600260169882) (lf 1130512367248523272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474425541) (lf 8191210135125922136086) (lf 128108474425541) (lf 128108474425541)) (lf 3359063)) (node (node (lf 120409073885339) (lf 17047519358) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 1130507971215212582) (lf 1613893) (lf 1613893)) (node (lf 909361) (lf 8560289158177139441734) (lf 909361) (lf 909361)) (lf 14630469643)) (node (node (lf 2886000675) (lf 139646433034294) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 1130534363252768862) (lf 121509793800333) (lf 121509793800333)) (lf 69826975227967) (lf 123154362794056))))) (node (node (node (node (node (lf 286725) (lf 119860458373131) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 5772050486) (lf 11476983971) (lf 11476983971)) (node (lf 990906280989720716) (lf 828743704423596040) (lf 990906280989720716) (lf 990906280989720716)) (lf 141304358953199)) (node (node (lf 83572078723204) (lf 10469670940) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449600047) (lf 139646433132616) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224209946) (lf 6272586616372495335436) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522845)) (node (node (lf 1543675923) (lf 15435874358) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 1130525561388253192) (lf 12953559197) (lf 12953559197)) (node (lf 1099005867796758692) (lf 828753601907441700) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3490139)) (node (node (lf 8043618172539944263818) (lf 139654620758136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1459212463588810756) (lf 1130517866820010022) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 7047094321) (lf 15435874315))) (node (node (node (lf 1335431) (lf 136348502523990) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 864793388808405050) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329734800) (lf 7305676339897124077576) (lf 123159329734800) (lf 123159329734800)) (lf 17248821441)) (node (node (lf 1206980094170578948) (lf 9371783744745506291740) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 864788446912544912) (lf 1117012568046501978) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305037) (lf 8191120057635816423436) (lf 15101305037) (lf 15101305037)) (lf 3391797)) (node (node (lf 46732801187861) (lf 15302393920) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551866543) (lf 1130534357749841932) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726941383) (lf 8560145025396877279270) (lf 135805726941383) (lf 135805726941383)) (lf 3408249)) (node (node (lf 14832345237) (lf 126455380754518) (lf 14832345237) (lf 14832345237)) (node (lf 126457193447558) (lf 138001058758704) (lf 126457193447558) (lf 126457193447558)) (lf 2056371) (lf 15302230027))) (node (node (node (lf 4630618117) (lf 102264782405656) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1053968769124974650) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376054855) (lf 7305793433487435923464) (lf 6376054855) (lf 6376054855)) (lf 3293449)) (node (node (lf 647185) (lf 1409096) (lf 647185) (lf 647185)) (node (lf 30239992635415) (lf 1117015860944044118) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699612319) (lf 8781559983183671934988) (lf 140202699612319) (lf 140202699612319)) (lf 3350935)) (node (node (lf 711652314142883974) (lf 1867980) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575609) (lf 1130517865746268182) (lf 12953575609) (lf 12953575609)) (node (lf 136355080093924) (lf 1071961177267748926) (lf 136355080093924) (lf 136355080093924)) (lf 83571944112152)) (node (node (lf 12819095707) (lf 1117015860944044084) (lf 12819095707) (lf 12819095707)) (node (lf 7047028805) (lf 138004682702958) (lf 7047028805) (lf 7047028805)) (lf 17114800375) (lf 9060401206))) (node (node (node (lf 319495) (lf 1143997876692123672) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1026943873228472384) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510256201) (lf 6493920523659648335884) (lf 6510256201) (lf 6510256201)) (lf 3227925)) (node (node (lf 3288473613) (lf 704564) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814563866) (lf 1103472077786349576) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564942032) (lf 8560145015501272629268) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663)) (node (node (lf 828746454143238280) (lf 1917014) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5570650179) (lf 1130514568150859812) (lf 5570650179) (lf 5570650179)) (node (lf 140203773485287) (lf 8191246185913173721150) (lf 140203773485287) (lf 140203773485287)) (lf 1409035)) (node (node (lf 15101075613) (lf 105558888153142) (lf 15101075613) (lf 15101075613)) (node (lf 981896882577490058) (lf 1130525565549002822) (lf 981896882577490058) (lf 981896882577490058)) (lf 2056379) (lf 1144016568994218042)))) (node (node (node (node (lf 548875) (lf 139651667968011) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 123151745466422) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 8191020976244990836744) (lf 7449747535) (lf 7449747535)) (lf 140204310388959)) (node (node (lf 221195) (lf 15704752156) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 139646433149000) (lf 16040468655) (lf 16040468655)) (node (lf 121510733373595) (lf 8191048000041778364428) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 1103463281961631756) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 7674737337554715590692) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 15944730714125) (lf 119858310889526) (lf 15944730714125) (lf 15944730714125)) (node (lf 112163408068740) (lf 1130534359494672422) (lf 112163408068740) (lf 112163408068740)) (lf 1666396739890462770) (lf 16643981323))) (node (node (node (lf 1597579) (lf 128657490919435) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 9150449853951027707962) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 7674638242969750470664) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 95118293049477) (lf 1008892084881096732) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 123151745466452) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690034775) (lf 936849886958714892) (lf 53332690034775) (lf 53332690034775)) (lf 3522869)) (node (node (lf 86321931657349) (lf 1671240) (lf 86321931657349) (lf 86321931657349)) (node (lf 1144019871287689374) (lf 134702523645972) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8781695141208057757862) (lf 8560181054193896308774) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3187075)) (node (node (lf 1302559) (lf 5771804724) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 1130514568956166192) (lf 4899528773) (lf 4899528773)) (lf 9224480056518695862450) (lf 105557411659787))) (node (node (node (lf 10000343173) (lf 94568201125912) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 112163071524928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641372183) (lf 7453376393276635529224) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)) (node (node (lf 1187979) (lf 14631141466) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 1144039664308437082) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139653010940062) (lf 7305586274501646270484) (lf 139653010940062) (lf 139653010940062)) (lf 3506497)) (node (node (lf 86871553228934) (lf 704596) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115557171377) (lf 1130496975293464602) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407411962027) (lf 1071964475802632260) (lf 131407411962027) (lf 131407411962027)) (lf 85765396856843)) (node (node (lf 14966841503) (lf 112162668757046) (lf 14966841503) (lf 14966841503)) (node (lf 5436416009) (lf 1130517868430622782) (lf 5436416009) (lf 5436416009)) (lf 2039929) (lf 15301263371))) (node (node (node (lf 1368199) (lf 1116976278525345816) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 1144039662563606592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5704851481) (lf 7305577262904345001996) (lf 5704851481) (lf 5704851481)) (lf 3227927)) (node (node (lf 5436219409) (lf 15435874356) (lf 5436219409) (lf 5436219409)) (node (lf 103916399583387) (lf 1103478674856214536) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789635) (lf 8191246162823429537812) (lf 15369789635) (lf 15369789635)) (lf 3293515)) (node (node (lf 85231410240267290920763402) (lf 15302656096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1103512761596231716) (lf 14161584323) (lf 14161584323)) (node (lf 139654017663206) (lf 7674737355146901635140) (lf 139654017663206) (lf 139654017663206)) (lf 12886040640)) (node (node (lf 864778000343957648) (lf 128655745876022) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1053962173196812426) (lf 1130517869235929162) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2105565) (lf 105558753935371)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301509131) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1144034160575987766) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 8191029983444245594120) (lf 6375989319) (lf 6375989319)) (lf 9445881521099734106302)) (node (node (lf 1269899) (lf 864785696924631068) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1144037459110920264) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 7305658327697637818380) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 14161207443) (lf 15704997946) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 1130496974353940492) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608643271) (lf 882806693175001126) (lf 128108608643271) (lf 128108608643271)) (lf 3539297)) (node (node (lf 156132597465100) (lf 128655344107578) (lf 156132597465100) (lf 156132597465100)) (node (lf 1630279) (lf 1130507971483648042) (lf 1630279) (lf 1630279)) (lf 2007251) (lf 102266124582923))) (node (node (node (lf 7158066364012550996100) (lf 1144037459110920203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 981896881435787322) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107586627) (lf 936849886690279432) (lf 6107586627) (lf 6107586627)) (lf 3318163)) (node (node (lf 6346382602072256233604) (lf 9150593952646429409308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187619) (lf 128657893621844) (lf 3557187619) (lf 3557187619)) (node (lf 69825364451407) (lf 8191210129628363997196) (lf 69825364451407) (lf 69825364451407)) (lf 3359035)) (node (node (lf 83572884127876) (lf 15033172040) (lf 83572884127876) (lf 83572884127876)) (node (lf 1581121) (lf 1130496975025029142) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 936849889374634032) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 4228112407) (lf 1035933474257109044) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 1103509463866605616) (lf 57729796874311) (lf 57729796874311)) (lf 8523817079) (lf 119852807651339))) (node (node (node (lf 11074117765) (lf 1116976278525083672) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 125358017347648) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120885333) (lf 8191291192222633558024) (lf 8120885333) (lf 8120885333)) (lf 3162383)) (node (node (lf 1302667) (lf 1917100) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 128658163105888) (lf 16644571321) (lf 16644571321)) (node (lf 193520556818512) (lf 828755799856988180) (lf 193520556818512) (lf 193520556818512)) (lf 3195205)) (node (node (lf 1677910025) (lf 15435874388) (lf 1677910025) (lf 1677910025)) (node (lf 141300197695665) (lf 1130525562596212762) (lf 141300197695665) (lf 141300197695665)) (node (lf 1126030764498763946) (lf 1071965575314260038) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 112160655245323)) (node (node (lf 12953313433) (lf 1008908577555300406) (lf 12953313433) (lf 12953313433)) (node (lf 12175256455500754599946) (lf 1130517868833275972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 141303956185273) (lf 112162668757003))) (node (node (node (lf 9739988966106397196292) (lf 1116976278525362200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 13690896456) (lf 3288719399) (lf 3288719399)) (node (lf 8120967193) (lf 8559955859918876213260) (lf 8120967193) (lf 8120967193)) (lf 3162395)) (node (node (lf 14026940557) (lf 12482723894) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029082) (lf 1103489669972656136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 936849887629803542) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 1130500274633703462) (lf 15235342531) (lf 15235342531)) (node (lf 1144045712696983726) (lf 8560199086184591867974) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 688139)) (node (node (lf 1335331) (lf 5637734454) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 1103509466014089296) (lf 112713566560397) (lf 112713566560397)) (lf 1810621) (lf 125357210992651)))) (node (node (node (node (lf 1335429) (lf 119852807929867) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 139653681233974) (lf 125355869642884) (lf 125355869642884)) (node (lf 6510223433) (lf 828753600028393480) (lf 6510223433) (lf 6510223433)) (lf 17249067233)) (node (node (lf 9887580933094851559428) (lf 837755296490635292) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450033) (lf 15705145428) (lf 1450033) (lf 1450033)) (node (lf 9224362949183415074970) (lf 8781397853597086302220) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309867)) (node (node (lf 1220629) (lf 13691781184) (lf 1220629) (lf 1220629)) (node (lf 106115691405471) (lf 1130512367516958732) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777063) (lf 999900283486847014) (lf 131407277777063) (lf 131407277777063)) (lf 3359091)) (node (node (lf 103914386186381) (lf 11543429192) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821732469624815622) (lf 1130517867088445482) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023635) (lf 11543830614))) (node (node (node (lf 2483101701) (lf 136355146457208) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 8265123232001670463546) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860928987282) (lf 7231979435594699227144) (lf 119860928987282) (lf 119860928987282)) (lf 3178761)) (node (node (lf 139275) (lf 1409076) (lf 139275) (lf 139275)) (node (lf 102266595197074) (lf 128657490919510) (lf 102266595197074) (lf 102266595197074)) (node (lf 105785658228184424664121374) (lf 8560181039900245147660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522875)) (node (node (lf 47832447000599) (lf 16643981384) (lf 47832447000599) (lf 47832447000599)) (node (lf 21475369008) (lf 1130511268676403222) (lf 21475369008) (lf 21475369008)) (node (lf 136904835916005) (lf 8560181059691454447664) (lf 136904835916005) (lf 136904835916005)) (lf 1105931)) (node (node (lf 1302679) (lf 136347495497780) (lf 1302679) (lf 1302679)) (node (lf 57729259986953) (lf 138002266783818) (lf 57729259986953) (lf 57729259986953)) (lf 8523800663) (lf 105557411676171))) (node (node (node (lf 13221798021) (lf 83568521445400) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 128655746056256) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510272537) (lf 5682263784414951669772) (lf 6510272537) (lf 6510272537)) (lf 3293455)) (node (node (lf 1433759) (lf 12885426228) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 1144042963648626790) (lf 1531963) (lf 1531963)) (node (lf 15101321425) (lf 936849887495585812) (lf 15101321425) (lf 15101321425)) (lf 3211591)) (node (node (lf 12416393367) (lf 14630469718) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 1103478676735262756) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 1071984267011932264) (lf 1957999) (lf 1957999)) (lf 1008892084880637963)) (node (node (lf 12953297049) (lf 1144016568389681206) (lf 12953297049) (lf 12953297049)) (node (lf 120410282221763) (lf 1130514570432561222) (lf 120410282221763) (lf 120410282221763)) (lf 1153058410180968632) (lf 125356808290315))) (node (node (node (lf 9740205143287027277830) (lf 10469425180) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 119852807913544) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 7010438364923710062604) (lf 1794139) (lf 1794139)) (lf 3375389)) (node (node (lf 1450129) (lf 688182) (lf 1450129) (lf 1450129)) (node (lf 12953559227) (lf 1130514566271811592) (lf 12953559227) (lf 12953559227)) (node (lf 128108474179749) (lf 7305793441184017317910) (lf 128108474179749) (lf 128108474179749)) (lf 3178841)) (node (node (lf 120409073901723) (lf 15705358438) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953868501719538221060) (lf 1130511269750145062) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7449944113) (lf 15033491552)) (node (node (lf 11208532131) (lf 13690896438) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989769924) (lf 1103512766159634536) (lf 990906280989769924) (lf 990906280989769924)) (lf 69826438225983) (lf 136348502523976))))) (node (node (node (node (node (lf 548869) (lf 123158993305611) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 136347495596086) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 7231790284410349322248) (lf 5436465227) (lf 5436465227)) (lf 141304358887647)) (node (node (lf 83572548509830) (lf 10469687324) (lf 83572548509830) (lf 83572548509830)) (node (lf 11879702699) (lf 123151745466440) (lf 11879702699) (lf 11879702699)) (node (lf 1558295504352788506) (lf 7010456379322219577356) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195173)) (node (node (lf 1812111379) (lf 1916982) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 1103509461182251016) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 7305658340891777351716) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 8043618171440365453450) (lf 11543314484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 1130525563401519142) (lf 125907840311491) (lf 125907840311491)) (lf 1657385142991847472) (lf 15436177510))) (node (node (node (lf 1597575) (lf 139646433148939) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 8043645209526441345082) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027423888) (lf 7674611221371986198536) (lf 14027423888) (lf 14027423888)) (lf 1157564758855778496)) (node (node (lf 95118293082253) (lf 9371810766343270563868) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995961004) (lf 1144034165810774106) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101304989) (lf 8560054939110678544396) (lf 15101304989) (lf 15101304989)) (lf 3424565)) (node (node (lf 83418980732527781374738436) (lf 126456722931776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200551866527) (lf 1130485979774369812) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143297191) (lf 8781505954281794551846) (lf 131407143297191) (lf 131407143297191)) (lf 3424633)) (node (node (lf 12684861581) (lf 136350985551958) (lf 12684861581) (lf 12684861581)) (node (lf 15436669062) (lf 1130507971886301232) (lf 15436669062) (lf 15436669062)) (lf 1859795) (lf 139649520484363))) (node (node (node (lf 2483200005) (lf 10201137176) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 9371981919621785370682) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376054807) (lf 7674728314962298044424) (lf 6376054807) (lf 6376054807)) (lf 3326217)) (node (node (lf 647199) (lf 1671340) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 1144037459110920278) (lf 34638307581975) (lf 34638307581975)) (node (lf 139653010940122) (lf 8781650055176219508748) (lf 139653010940122) (lf 139653010940122)) (lf 3375425)) (node (node (lf 711652314142883974) (lf 1917132) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575601) (lf 1130525562327777302) (lf 12953575601) (lf 12953575601)) (node (lf 16644907238) (lf 891820490707484740) (lf 16644907238) (lf 16644907238)) (lf 1008889888475185176)) (node (node (lf 14966579355) (lf 15705342004) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 1130511271360757822) (lf 4899512329) (lf 4899512329)) (lf 16712130791) (lf 5771804683))) (node (node (node (lf 581639) (lf 83568655761432) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 1053965470992695360) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8120967253) (lf 828743704692031500) (lf 8120967253) (lf 8120967253)) (lf 3326229)) (node (node (lf 5435957261) (lf 14630469684) (lf 5435957261) (lf 5435957261)) (node (lf 1414162721943142426) (lf 1130493675550572552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024035) (lf 7305793440084505690132) (lf 6913024035) (lf 6913024035)) (lf 3162443)) (node (node (lf 1269787) (lf 17046683734) (lf 1269787) (lf 1269787)) (node (lf 6644392003) (lf 1103496268921569316) (lf 6644392003) (lf 6644392003)) (node (lf 131407411994799) (lf 8560181067388035842110) (lf 131407411994799) (lf 131407411994799)) (lf 442379)) (node (node (lf 15100747921) (lf 981890277923356726) (lf 15100747921) (lf 15100747921)) (node (lf 1053954476615417994) (lf 1103509465343000646) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2105595) (lf 1144016568389681163)))) (node (node (node (node (lf 286739) (lf 9060401236) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 139646433148982) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 828744803935240200) (lf 5302214727) (lf 5302214727)) (lf 140204310388927)) (node (node (lf 352267) (lf 136349911810076) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1144034160575987784) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 8781343810401557757964) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 12013707411) (lf 12482838586) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 1130484879725854732) (lf 69823350956091) (lf 69823350956091)) (node (lf 56631493189671) (lf 828755801064947750) (lf 56631493189671) (lf 56631493189671)) (lf 3342687)) (node (node (lf 156132597514260) (lf 112162669690938) (lf 156132597514260) (lf 156132597514260)) (node (lf 125357547602052) (lf 1103478677137915946) (lf 125357547602052) (lf 125357547602052)) (lf 2023669) (lf 17046790270))) (node (node (node (lf 1335443) (lf 1144034160575987723) (lf 1335443) (lf 1335443)) (node (lf 126455515504774) (lf 9371810782835944980538) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839167571) (lf 855785093397463048) (lf 5839167571) (lf 5839167571)) (lf 3227907)) (node (node (lf 112710479093893) (lf 1116978477548601372) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 15704178772) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 1044936278015803404) (lf 69825498701915) (lf 69825498701915)) (lf 3359031)) (node (node (lf 702645114753925252) (lf 688200) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9371810785588751483038) (lf 1130507970007253012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076843046387410583718) (lf 1044936280029069354) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3219847)) (node (node (lf 2080595991) (lf 102259413696564) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 1103496269726875696) (lf 57729259987013) (lf 57729259987013)) (lf 2040053) (lf 13690634251))) (node (node (node (lf 11074084997) (lf 94568201240600) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 105558754000960) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 103367511432038389123694614) (lf 7674737322161552801800) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3260685)) (node (node (lf 1187975) (lf 15033794656) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 1053968771272458330) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139652943790238) (lf 7674584206371291693076) (lf 139652943790238) (lf 139652943790238)) (lf 3522881)) (node (node (lf 1253401) (lf 14630469716) (lf 1253401) (lf 1253401)) (node (lf 12953559225) (lf 1130507970409906202) (lf 12953559225) (lf 12953559225)) (node (lf 131407411765419) (lf 936857586492899398) (lf 131407411765419) (lf 131407411765419)) (lf 85765531074571)) (node (node (lf 10671595673) (lf 102260219002934) (lf 10671595673) (lf 10671595673)) (node (lf 57729796874249) (lf 1130525565012131902) (lf 57729796874249) (lf 57729796874249)) (lf 206716307161192) (lf 15703916555))) (node (node (node (lf 1630343) (lf 1143997876692221976) (lf 1630343) (lf 1630343)) (node (lf 846773498580074636) (lf 1053968769527627840) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120868889) (lf 7453151215494289850380) (lf 8120868889) (lf 8120868889)) (lf 3277079)) (node (node (lf 9731940489) (lf 1916980) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 1130500272620437512) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 8560226080294565445652) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 85232590831888008332066826) (lf 126458870415456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 1130534359360454692) (lf 15235326147) (lf 15235326147)) (node (lf 131407344877742) (lf 8191246189211708604484) (lf 131407344877742) (lf 131407344877742)) (lf 1105992)) (node (node (lf 1008893188419813520) (lf 1116998268757737526) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 114912724082885) (lf 1130525565817438282) (lf 114912724082885) (lf 114912724082885)) (lf 2105533) (lf 105558888153099)))) (node (node (node (node (lf 1106053) (lf 15704162315) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 1117015860944044086) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 7305604282303086018568) (lf 7449731143) (lf 7449731143)) (lf 9445881521099733975230)) (node (node (lf 1400971) (lf 112161730035740) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 128658296324168) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675210) (lf 7453232280287582666764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162411)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 1130500272888872972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608643239) (lf 891813892429758502) (lf 128108608643239) (lf 128108608643239)) (lf 3285391)) (node (node (lf 10537361557) (lf 1144016571477246010) (lf 10537361557) (lf 10537361557)) (node (lf 56630687899719) (lf 1130511270018580522) (lf 56630687899719) (lf 56630687899719)) (lf 2007219) (lf 105564659515403))) (node (node (node (lf 1089541) (lf 15705341963) (lf 1089541) (lf 1089541)) (node (lf 1342097980609806346) (lf 1144016568389894202) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107586579) (lf 999900281473581064) (lf 6107586579) (lf 6107586579)) (lf 3350935)) (node (node (lf 7526974222789667537028) (lf 128658162548764) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 1117015860944044116) (lf 3959873587) (lf 3959873587)) (node (lf 69825364451359) (lf 7453376395475658784780) (lf 69825364451359) (lf 69825364451359)) (lf 3391803)) (node (node (lf 85771907383428) (lf 1867848) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028272) (lf 1130500273559961622) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032807) (lf 8560145030894435418160) (lf 8121032807) (lf 8121032807)) (lf 3408255)) (node (node (lf 6375596055) (lf 13690798132) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 1130534360165761072) (lf 44535120453641) (lf 44535120453641)) (lf 8121147479) (lf 15301246987))) (node (node (node (lf 13221601413) (lf 8043618169236979400728) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1117004870659801152) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167513) (lf 8560226073697495678984) (lf 5839167513) (lf 5839167513)) (lf 3211535)) (node (node (lf 1433739) (lf 16644407416) (lf 1433739) (lf 1433739)) (node (lf 136352328261784) (lf 1144039664711090272) (lf 136352328261784) (lf 136352328261784)) (node (lf 123710025212113) (lf 828759098391920660) (lf 123710025212113) (lf 123710025212113)) (lf 3227973)) (node (node (lf 1677893641) (lf 1917012) (lf 1677893641) (lf 1677893641)) (node (lf 17248559289) (lf 1130534358689366042) (lf 17248559289) (lf 17248559289)) (node (lf 1126030764498567338) (lf 1044946176573243466) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 85767544340491)) (node (node (lf 15100797081) (lf 125356808290358) (lf 15100797081) (lf 15100797081)) (node (lf 1486230763019452426) (lf 1130525565414785092) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1153058410315284712) (lf 102260219002891))) (node (node (node (lf 79791760533807327459983364) (lf 1143997876692238360) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 126457528238152) (lf 4228259887) (lf 4228259887)) (node (lf 8120770585) (lf 8781316788803793485836) (lf 8120770585) (lf 8120770585)) (lf 3195163)) (node (node (lf 1187977) (lf 12885426230) (lf 1187977) (lf 1187977)) (node (lf 9224227824150619963546) (lf 1130511267736879112) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15772442819) (lf 1044936278686892054) (lf 15772442819) (lf 15772442819)) (lf 3490133)) (node (node (lf 102814874558611) (lf 15436906598) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 134702523793446) (lf 14161633475) (lf 14161633475)) (node (lf 909417) (lf 8191291226307494019142) (lf 909417) (lf 909417)) (lf 1106006)) (node (node (lf 2617548835) (lf 119852807815222) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 1103512764549021776) (lf 121510062301381) (lf 121510062301381)) (lf 1153058959936684220) (lf 128655745875979)))) (node (node (node (node (lf 1597573) (lf 123154362794070) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1144050653250650166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396644407632502259728) (lf 7305658325498614562824) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249067201)) (node (node (lf 9887580933094851559428) (lf 864776894657511452) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1369129474381430800) (lf 139651667968084) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101305051) (lf 7010528436916257636364) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 29139004497941) (lf 12885590080) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117051) (lf 1130514566540247052) (lf 140200686117051) (lf 140200686117051)) (node (lf 135805324288199) (lf 1044936279760633894) (lf 135805324288199) (lf 135805324288199)) (lf 3391859)) (node (node (lf 121506572230797) (lf 13691617366) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848774) (lf 1130525563669954602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023603) (lf 11543429131))) (node (node (node (lf 4630585349) (lf 139653681233931) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 1053962172055109690) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704818709) (lf 7305766411889671651336) (lf 5704818709) (lf 5704818709)) (lf 3211529)) (node (node (lf 139271) (lf 1409078) (lf 139271) (lf 139271)) (node (lf 169328347856932) (lf 1144034160575987798) (lf 169328347856932) (lf 169328347856932)) (node (lf 105785658223678075989245982) (lf 8781541968785162420236) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211583)) (node (node (lf 84022336846697872777953286) (lf 17046683720) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691421881) (lf 1103490770423824406) (lf 106115691421881) (lf 106115691421881)) (node (lf 136355080093924) (lf 882809992917844030) (lf 136355080093924) (lf 136355080093924)) (lf 10201653272)) (node (node (lf 1564831) (lf 5772050484) (lf 1564831) (lf 1564831)) (node (lf 5436416069) (lf 138002669437008) (lf 5436416069) (lf 5436416069)) (lf 8523800631) (lf 105562444922934))) (node (node (node (lf 1105927) (lf 83568655663128) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 1144019866924793920) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120885321) (lf 6051198665889813790732) (lf 8120885321) (lf 8120885321)) (lf 3326223)) (node (node (lf 783713206245867654) (lf 589876) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 34638576050203) (lf 1130480481410842632) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 999900282278887444) (lf 17248821471) (lf 17248821471)) (lf 3227975)) (node (node (lf 10268876937) (lf 15033172054) (lf 10268876937) (lf 10268876937)) (node (lf 4765294659) (lf 1130500274499485732) (lf 4765294659) (lf 4765294659)) (node (lf 8523735143) (lf 7305793463174249873470) (lf 8523735143) (lf 8523735143)) (lf 125354794778635)) (node (node (lf 15100780697) (lf 105557948629046) (lf 15100780697) (lf 15100780697)) (node (lf 129206375243971) (lf 1103496271203270726) (lf 129206375243971) (lf 129206375243971)) (lf 2089211) (lf 1035930177937129530))) (node (node (node (lf 684626317392527492) (lf 102265050841116) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468971) (lf 123151745450056) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 7305586270103599759372) (lf 52232909840411) (lf 52232909840411)) (lf 3391773)) (node (node (lf 1712273) (lf 704566) (lf 1712273) (lf 1712273)) (node (lf 12685107373) (lf 1103496267042521096) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867797004484) (lf 7674737329858134196246) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3277145)) (node (node (lf 120409073868947) (lf 136354877866086) (lf 120409073868947) (lf 120409073868947)) (node (lf 1459205866317692932) (lf 1130512369261789222) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7449747505) (lf 15033171979)) (node (node (lf 11476967587) (lf 119860458373174) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 5460866824533992112136) (lf 936861435992506508) (lf 936861435992506508)) (lf 1720444884563640414) (lf 139647037456456))))))
set_option maxRecDepth 524288 in
private def p24170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b475d4ed985160cba767c0dd1d9d3b5e04782349dab17ac2f085e504de09b4769c28704a53b0e2f085e51d853b4639b86b78e621ada767c0d105553b3607e82aa9d9701bc1b483a29d93016409a46518e1a1942152c0f304c20a92763c28905553a2e04980f304c23a2a762c7270d953b0e102828f04a53b0634e80150e1a18ca75fc28904510526035810b02913af62b88b489d770a2438d4eb98b6a173a75bc7370e071cc438147278e521c9a754c65d019525962f085e5122a177c4c18965062a241a4b2c5e10bca24542f189690bbe260c4b285bd0966180c39b87310d6e3aa275ac2b3058139ce1298b94943b0cd42f085e5143a3ad46d44a7180ca17842f28e15043e39cc5a64a1d8bbe178450e830d062a29c250ec5df0bc2287418789ec9d6b0c444ec4eb384761a6c390868f1cde3ac6283856c9d5f16f425886029d5b0acc15f4eab812a17842f28251049e00bc06e8e049c6b06ec71a4ea985c60acc47746638cc61cbc31f408181ee02026cdcd9b15c512de0b584b716a93a5e20a84111d2d3a9e0778e809d4b177c2f085709d47178446a46978e5a1a5a750c0ef00fd3a7e2bf8bec9d3b178c2f08b9b1bc22e6274dc7210d1d190639086409d33178c2f08afd1bc22bea746c0651d192e162bf8b849d2f2e046f08b7e9d2b018c065866d02851ad639a86b497d3142c2888be89d2703a40728e591c4e2b7a58ec5e30bc202646f083e9163a0fc45f04e91899e2e7a747c4471579375e0268dd69d1b00ec03a4bdd970214445ee464b8e5e192a589cb851c4e2c4a745c05501693a26047806503f639bc11b868d1d0f1cbc34c4e619cc21a3a742c0651cdd3a0e32a872d0c913a06049804b016939762f285e114891a2e03586370103056c04046378bd617a4025804d035518d637280cb0c6e197a315c68b0d2618ac31a863d0dc63972318c6311cff19640654e7d8196195432c862b0c6218f436f8e5d9cba01e273dc0cb0736196473cc7210dbd39de349870d0dc539d6032806716fd39ce0fa82529ce338645e04e6f83f60882713c0930bc617847134e6d8bc6177c2674e6b86c611fc1ed4e6980ea000c09f4e67809e368a5dfc57f177d399604c80de9cc71784494466d8cda398639086589cbf15fc5804e5d800e0e6a72dc08d011e2d3272cc0ed01d22c02334c72d0cd1384e03a80cb1c2618f272bc2951cab01b41144e53852a39462f285df037e0cca727c2910665393613a80650bca177c34f8335065538b614a83329c3738b43454e0f8bc6177c707869f17f2384470d4e4b835e04fa71ac1991c693926396868a9c8f01a403f4e459c6e3902721c72f0ced39062f585e50bc209ac1378097052238f271fc26f1c7b07fc1294e3b8bc617842ef8de107ea0fc45f58bdb17f20d7c1d58e39099e2fea36dc72d0db538e620480670366032c32a86590c5618c437786df083e12b41cc4e37837e17942ef828b068e0cba71ac5e50bc6061604a81849c6707147024e3182160512337c66f0e2e1a42717c13f00ea19a4716c72d0c7938ae39786629c5317942f08e1d812e3872713c3f107d1389604c83ec9c4718d43494e218d26032c31a865c9c3f17942ef832a9c3b0a441274e1b9b2a2fea10ece191789086610c801d043938662f285df1c2f0d141954189812a062270ac1fb043d062608981888d3f0a7c065869f1c271cb432a4e0f8bc61784076829f0d3e18ac32a80cb080e10247074e118bc6178420a84111c1f2fac6f08bf09c1b034406983329c1701b414a871b83fa08a231dc63b0e3516462d08591009e01442814e09803e00cc10b4e0780a2365a702c5e50bc60cb604a818886570cb406e832a9bf737ec35a4209840e08242d64e0381521012700c7250d4b1cc43524dff840600d26fec5bf0c051abe36386a78e6a1aba31cc6a7067618e436547338e6637ee39a86a29bf304f416647018e021cd433e4df78bbe171430a4df58e0a1c4c35d4df38e6a1c026f8c7010e6a1c8a37dc7350df537be3408ded8e521a9a6f5c20d05260932182c3050bed37a6148824a886f10c421b837d002a1b4c39686289bcf006c018838c810b01a40424de586060bf44c74de386e20f926f0c09906e20fb22eec6210bb937666ec8c570772313a17cc5e505fe0be26efc5e505f137762ef861f1bb70c0c2fb4dd987960ecc6294dd780d203dc0af80809bab1b846e9c7170cdd147e03783a50a2a147c2d64dd183960532101c201040616b26e7c06f0745373604c85e107d9372e0b0812e9b9303dc0de815b03d9371e25284009b8b07042644dc38c4617726e0c5c70bb536fe01881369b7b03dc0de815b03dd36ee07b80691b73058c03f4db7894a10126dac0cf01b207c26d9c5af0bb936c62d785c50bb136be26e842a9b5b0aac6d5c0dd03e136a62ef85e10bca29226d3c0691b4b03e40414da380d2020a6d0c0fd06a60aaa6cfc28d0ae50f9604c83e489c7138c27085f689af136c26b85f69b3b10ac06884ca9b372bf423f8b049b2702641b58d929b3301bc1b483a49b2f01a407d80829b2b070426e84ca9b270fbc1f24d9189520c1c2fb4d8f895217da6c6c293049d362e102824a9b1312942fb4d878a4e08c26c2c5b50a5e14cc29a855d0b9e18043918d838e6a1cca6c0c119030535fe15b830d05c108c6102828f046135f625684330901) (q (ReplayFast.packedGroup 6 0x36406a85e30bc20fb4599836b178d1b0e0dd81311dce396c59881ad00c23c4c59b80cb0cb61c5c38586c312ca2d845d18b3d1735383e1d8807896c33c4c4b281bb02623b9c72d8b31035a018459b80cb0cae1cbc34c82df046a04c406e80d903ea08a25afc0d101ba0aa25adc507045d2d3e2f185df0bca290451d847f089a2d0a59ec1ad037a070459a8b9f089a17f423f84be966f09f478146c381aa178c2f083ed00661b0a599c6590e421b7c1ae803300c20ec4717839a96633c4c20b841503822fea593c3ed173529c60e081bf179d298e32086f294c3177c2f08f06945f09f416f8a11802608ea4f8c44d0bfa28ea4f4c3bd1247018473e485b9bc22fba361c13101ba036411441cb979e072c59d46c18caa032a349ce27179519ee0fd83188ca3178c2f08411082a2f2c6f08bc88c5b18b4141828516f518b65c6828117a112e62f185df172a2e6c2fe847f15a10d962888e6e858b144473441d98bbe17842f285fd05be2922098c1bd038207640dd81ad01ba035403085e10bca2cc45998b47011a0b1477e8131166a094c0198f1316920a0c1b2831901d2038c77f8b3686cb0364283851107522d0219bc5df0ae10c6671082208263076406e85df0bc23af40ec8b3304f607045a38efd03762cc406e85e30bbe17840988b4308fe2b4c2fe8e51167504c616281bb166202340d680d500c2178c2f08de107da2d04018801f06ba0dac2888b3d007e0ec41cd86dd0dbe1cbc390862d0cb20054065810701c62c9c5888b3902c2068409842c9861a0c4448c42c581ba03542f085e503ea07ec1298b3483b3216c16282c9058e19ec361836501c60704163865102120b1c14080dd01aa01842ef85e10bca0cdc16f81d90446087c28381f503ee15d41298b5f16b62e8c58a85fd1d1607444f841d9835a178c349868f0e1a1c8433886c102860c6425884b313ce07645084365858e19ec084808d050206b403081c10ca20d940fb821f0d261a3c38687210cba19c436080cb028612e418c46518bca2f045d9835313ce19444e446c390b60b1416482c70cf601840748f130d8607045fd808d050217944918b9f05be23d2491c1ad01ba03542f185e10bca094c01983ed0d3e104c5f746c380c20a0416380e91e2619ec04681ad1c1e17f420c86c28cf70a040dd81ad01ba03542ef85e114c629c434787210d820c642fe857116ad0d9606e85df066e0b7c5af836506a6279c4f88169095e227c0e989e886cb2e4c7728b60866f178c2f28a2f13a50b260dd82c9169e216c09d80dd03823c041628edf17720cdc1b28f1317a10d9e06e857086cb06ec5a78e7300c2178c2f0828306ca0884349870d0dc60d9c5e5847f14c10d962f185e10a222f246f08bcb08fe248a19bc1bb169e02340d6806106a63bec07482751e262f4420c869e8593037472842c58376037474b81c1058a39445a742c581ba3a5c780833510b6177c2f08e1f1e0a39cc04681ad01ba036403085e30bbe17841628bcd01d6102c06586570cb21cbc39086e90d1e0884283857517a214445e48de1179611fc1ea835d07490b1676f82c9058a39cc084806106ca0884349870d0dc60d9c5e5841108fe0cda1b3c0d50bc617846f083ed17920d74226841507410d9606e80d90bbe1784283857517a214441d38bc8866f02340d680610cba18cc33d80cb02de03a40c58f0f066e0054364836506ce1c7e398871f0b193b7e73981ad00c23c2c10f86930e1a19c40aa8ede9e1703742ef85e11e0b0a0c7854f019ca22f3a74bc85b058e3a5a328c08d0502037406a80610bc2179416f8169173e094c77981f51646087c0718039013a19443494e978bbe17944858b55861e23d2531c1c116a928be2ef85e513ba12cc4e8485b8376037406a85e30bbe17842f28b4b1ca207045bd8b8710b6289c23f8b811bc20fb45bf8033089a094c5b882df13a20c4451d4a278bc6177c2f28f01061a0c44520485b81ba177c2f0885b1e09279e2f185df0bca279c5318315144d216e0e08b8701ba39445bd81bb1696177c2f285fd1d2e2dc416f89dd145e075442d813d14753a5e0e08b8701ba39445bd85fd050a3a5c0dd8b4b011a06b406a80610bc6177c2f085e504a600cc1f68b8108fe298c5bc835316ea03a434f4f1586d20e32786c0611e190c5e16f83169e2703747524f118c821a82787c0d101aa00dc01c803f16323c3c5e34e7381ba03542f085e503ea07ec7394f0f87f202da03ec06100f93c3601e80749e1715c45e84f0981ba177c2f0840f08262f945fd8f078a4e15d2782c57117193a5e2f185e11d2d3c0e1428ba29cd30ec41cd4e2f8a0e08aa322c0610c8a1c34349821f001e0014717464580c219143388e689c2310647084e619cc2088a780c5e30bbe179450a830f13a51b0e06583190cb61c5c3614eff9de62c4277ec5e30bc2104420a8b431bc22d0277dcba7058e2cda71eca1d14551a76386869c96bf17842f28b5f1722025c71e4ef99df22d5a772c1ff1dc93be616f8ba28daf1c8436b4ef783fe09aa372c6c50dc93bd61a182aa9de7024c2f085e504ae093a778c28d0ae13a0e74180ca9ddf015412d8eed83fe085a775c65701953ba65c882df174d3b9e04b8ec29dcb17842f2809704aa0942771c06101c6027403b8ee18c82193276fc109027d3b7616f82349db710cc25684829d77) (ReplayFast.packedGroup 6 0x2dbc0ec8ee71c2202340d98061166e032c32e870d0e322e8c2fe85630a0e08be036822e96df026409885e10bca038407180eb145e094c01280de83b30084185862d0bc2178c04e80991c2206cc04680610bca032c32a872d0c9207641528add84a600cc1f647e982d22922328c03901410a962fe80210b3217842f1809d1bc2168429985df0d862dc42888adc83b3026404681310bc617842f28ba304a600cc0ff83eb16de38ec01e80a11649027623f80211c2206cc046809d03b22f2c14a828b054a2f520ecc47f0ca22e6c01081d88fcb17f452446518042027423f8287175a15ec5f8409d96fa008423f8bf10262177c2f2809d0fca1942152c0e905491f965cd85df0bca0b7c2fe87e90fca2e8607f80de973b05740a5409d804211fc5f88e110366023404e80e901c62eb47798b1e96fb008423f8e11036602345f680eb16fa2e745cd8ba117960a541458bd5970239345d64ba188fe07660ec8bf0973b2fb45f8828717392df623f8bed01d600845f88e110366023409880610bbe179404e8b9b04fe032c32b872f0d322df4036865117da2fc42ef85e505be17f43f480df01fa2e762bf8bac96fb04c42ef85e50ca22e040fd827f074b023476e409d80c217842f280971d86094c5c08025006607d414183190a0e0e945ee4021813a008404680610bbe17847528271052e0a4c5c38b9f03f63aca4f4c0e9081e27a25a7c40700c20d8c5a74b6580c22d3e1db839a8cf70d0c5e0409d813a106c7528293052e0a3413880d708fe06cc010808d0bc617845a78de107d2389c1f783ed06ba2d145b480610bbe17842b685070c6219ec5bf463180c210543188b6496d303a40718b1696cb018436f868f07360ec47378b7c968b11fc0d9808d00c228bc74e8b9701c600e420a8b44969f0a4c14b827100c22e6c33d8b8090b303a420a850d13d119ee0fd85df0bc23aca04ecea5053209c406b847f0bc6178404e8a7117962f341f6835d13e102767528297051a09c406b847f036602342f185df0bc2027442c8de107da0d741b58eb10cf52d161d881cb8396032a33dc1b3011a19ec5d88be117aa03a420a8b278762248a33dc1b3011a0184075840b13e219ec5bf485980c2177c2f08bed170203ac20581fb1d620c6204ecea50526036c23f81b3013919461998bca854b38dc5d6409d854a3a72010c021013a0a645a28bce813b04c42ef85e5168a0ccc5e7402182d205ac04680610042216420d8ea504e20a64349865101c600e4741809c90b7009c06f4859804202342f485e30bc2216404c83e907da0d741b5840501363a9413882990d26216c5384859804211fc09885df0bca2f2c14c8332804311fc2f185e10bca0b7c42c80250042009c06d8253164d2d162ef85e105be29845cf4b3b853215c242cc5df0bc20b7c42c8a610d852a3e2f280970bc20a4c12980330bc60fb242cc2df08fe05a40b5808d0262018420a82a5083603fc5478b9b145e0264071803901be027c1388e82854b105423f808d026217a42f185e1054a02641f483ed00660d741b5840510b203c44f880df05262e72152c0610bc217945cd8bed012e3b0c14980eb05492a3e2ef85e114c30a4c2b849f1811a216e07583b71c7121662f085e504e209dc06f825301e62e42152c253076e2e040ff828116ca032c01e81cb8cb2190403c413192ca178c2f085e5037e07040e58131054a2afc5e742a58396178c2f085e5147e04c40e581bf037a178c2f082df1d1e2cea098c0dd02620a9475281cb038206fc77380d90bc6177c5ca8b99173e2e8c2fe8a8f07460e9c1b48521172e0f245d041cb854a070409881cb01c603ac77386c3037e29c416f81bd14c217842f2815510b2075471e42a5838206fc0de81311dce178c2f085e51e260a9442d89f1157f0b7c51f4abd97f611345a449f18bc617845e78b3b089a2af242dc5e30bbe2e5459a8b9f174611342fe8abe854b3c4c0e081bd037e072c07580e301d204c47738a2f14c21a4c16f89f110b611fc1528bb293e32c444f88b339646389c5f949f18bbe17944f84b11964a389c5fc485b97e22fbc2fe8b4e854b04c477381cb01c603ac0e08a2f037e1a4c16f81bd14c2042406181bb1cb603741b1847f1646216c5b48e8b03a20a92349cbcf179a2c6423f869294c32cf45888e27168928be5cf8b15173a11fc7138b9a90b7018401e81f91d8208ea0e5c965039606ec0988ee71cb606b406e80611c3e06f40df81c11666216c06586570e5e19dc34c86e91c4229842f085e31c4237847288a2f021205c416f83d9179539462f185df0bc22e545cf8ba31c5f17f45694e2196822e645e4810905be05c2517cb3b168628bc1ed465f8cbe032a70fc1cb037604c47738e5b035a037403081bf038229c459986c310b6032c32b872f0d3208e25b0c5fd1b5108e616f8238967b2d1c23f8b4296672ccc13e827f179229845e84b339dce2e545cc8a61166d2cc659b8b3090b703742f185e11d4a38445f28f0910b529c62f185e117922f3c6f0847f17951b0e74e847f173d072e4b281cb0d86178c2f081bf14e22ccc59d844d179611fc55e4b31972a09fc5e841cb8d862cc478981bb02623b9c72d81ad00c204ec0e481cb172a2f4413f80cb0cae1cbc3748b331cd62f2a599c1bb02623b9c72d8b31035a01843618f1317a22e5413f80cb01ba))) (q (ReplayFast.packedGroup 6 0x56c07c806b010d12f62f185df0cb61c5c3858e9100422bac5cd8ba308262d345ca85fd08fe12f4268868b1b7912e65d185a10b322e642998a7109712c460258ea095bb0a341554ad1846a003c0fd8171170211fc5c34abf811e3a52010c02112c929c65d1851116e1291e07e80de944f1b6c31e463580c2024431a8b4e8cdb2dec10e85e30b4216642f085330cda2f224f3ca2713cd29060368521074d25a62f185e10bca2afa33dc1b10cf61f92010c5e10bc600844b44a3d8bfa14445684a118bc6177c2f282df0bfa2902491c0cb0d26195a48ac5e30bc2179455f8b9e90b7178c2ef85e5148228f42588a388fd3178c2ef85e11c5d0f561b183d48fcb06c40d98bce8fbf398406546e984f6385236fc6dd0d271cbc374468f812e0a1c06f43e981320fa232ac06101961954396863d00f2001418c466d8a222b3a098c0cb0cda0502010c0210bc6177c09884ce8cf7178c2ef8d95179919762f18dcc8cb3177c2f085e51cba157c524464580da0a2406f46318786107a2bcc5df0bc23bc211dc5df0bc208ea051c1b1011a028a11dc2970ae108e6163864483b309dc1408b748147042404ec2c71d290086010809d03b208e40518e71179d028e11d808d03620b7c051423b81c603ac59940a397f609fc2f085e31bc22f9420b806101961954396864904762ecc2bf8bf31c4e028a11dc5e10bc6378411d8bfb17ca105c13f806101961954396863d0cb21c8436f868f0af201b432b872f0d3204c4144885b17e618c45ad8b648c6309fc508457997f609fc5f28417026201842d085990bca2e1c29981fb0a2208943ef839b058e001c5a38077029e052a11cc021013a2fec2f085e303b237845f28417013202345cf8ec3170e0a0c288863104722f3c0d885788c6302745cf81d901d22dbc1438bb28af308ec2f085e31bc2248c5f2423b8bc2178c6f08be507620edc5eb8d9317e50766010809d011a076407480e317662c8c71b8bcf06ca2e7c16f823b051236845e0423b8bbe17842f28a4901d22ecc0718b2306ca2e7c0618bfb170e07ec11d869b0e421a3c2af80c300c239ba25bcb8717f616842cc85e10bca2f9429983ed8a2229121b2c2871de50766010809d17f62fbc20981d9179e0d947298b8686cb027404681670bbe17842f283651766260c72684b712290d9609885df0bca0a2c33d832e847304c42ef85e51c9d0766010809d17f6104c046806103620a1406586570e5e1a640ec8ee704722e7a0ecc021013a2fec209808d0362018414280cb0cae1cbc34c8b8703b22e7c16f82c583f608ea0ecc09d00422fec209808d0362018414280cb03b215ec5d941d98caa1cb4324809d011a0a1c77980a38ca22c8a04ec021013a028c16281d906ca038c0758e530d250d960518021013a0b140ec821d04fe38440d9808d00c2032c32a872d0c920d947298ba70afe194434943658042028c04e82c503b20874098828910b615e471b8bcc83b306cc04682df03b2038c0758b61162107665b08e1104fa018406586550e5a1bbc32485e10bc637842ef85e517d60d940ec891886cb194458842c58146027401083650cba0b1407480e301d61a4c14587e8858b008404e80a306ca197410e80990bc617841f6836b06ba09c46f08e110366023403080cb0cb21c8436f82c505162b743188511164d0b16010821d00c229c45bd82c5178d197604c85e30bc20fb41b5835d04e216646f085a10a6638440d9808d00c2177c2f282df0cba032c07180eb163a2c442fe8a470a222c4a32ec5df0bc217943f286590e421b7c708806117d62f6c6d483b109660e621b2c09d162e0d9407480e301d61a4c71b87e886cb028c0108b170bc2178c04e8de11c2206cc046865d15ba384404681b3043a09fc03080cb0cb21c84347836516f62c9e70c8b7895bb2f245bf8e4d175519760108e11011a06cc0518b17043a09fc03080cb0caa1cb437785e10bc602746f0813110b62cdc593808d036609fc03080cb0cba2b72593c5e10bc6378409885df0bca07645e4832f06862eea32ec65d164d2b7609885df0bca2dec56e832e8cbb1974386871904fe14442b1485b8132178c2f0885a966f04c42ef85e506662f32593ce3717912c5e01085e1013a028c0d9808d0bbe179416f87e5162e038c0758b10962f2e340fd827d1c220184517c0cb0cae1cbc34c823490b7040442d83ec83b30edc257841e814704c42ef85e5014607647738e2d1729076601080a3043a027404c8e11036602342f185e103b228bc1388291050e0fb45388b7b174e0dac28880e9164e2f1a517c1d9145e027256ec34316f128be2f185e10132179456e49f18bc2157c72e81691171087610e8bd083b300845d18b7105061b0c04e80990bc617841f6835d06d627c45a240a3813a02640108e110366023403085e30bc2076413883ed06ba0dac0518ee705121b0c5cb8b9113e200fc0748a2f054b032c32a872d0c920282051c09d0132178c2f081d907da00cc13885e5054a0a1c12880a301d203ac3f4cb691c4e2ec2051c0210bc2178c04e8de101320fb41b583e91c2206cc04680610bbe179406586550e5a18f459b85fd0fd2389c524808d00c2032c32a872d0c9205a4051857b162d1fa62f485df0bc2179420280b30fd2177c2f088ba966f01845f58bdb007e383a152c021054a2e8a0ecc09d0042) (q (ReplayFast.packedGroup 6 0x3dc3f180de87470cd42f185df1b2a2edc5fc840701da0e8a18bc235043a008418b8afd17e22fbc2fe84b5072a2ef225ac02115fa12d425c8bbc862f0c5c01084b70b222c145e0839581ee01a404b85e10bca058c25c839500fd12de18b84b7173e196e16f8a1d117112de18b859087db00845758d9b14222c1218bc235043a07640d8808d004217ac2f3833506b60c5c57e8b81175a2fbc03480651c2212f41f68b1e896b17ac2ef85e51736099c16f8996862f179c10e85eb06b608d418b84b5096e196c0108d9b0fd22c1225bc0970bd617842f2824f01b6034c06e84b702c612e4128c26f04a2007403f44bd81ca1a7a25bcb9d0cd912d61b2833503b206c4046802116162fec03481631c2212d45888b24896b03941d14365812e00842f085e515de03dc0b184b906ca0e5600e804b1daa09421b2c0211c8e2bba18bc5e7043a17ac1ad8235004212d41b2839515d22dc45c3868b062e28421b2c5e7043a17ac1ad823501a206f40e883650cda12e41338e80872b087411a84b508260e5425b865b0cd90fb602583ec896f104c1ca80f1012608d410e829b00d6037a1cac065043a0e5411a81d9036202340108365131e2c5457580e501ee12f406544b5804217ac2f185e516163be45fd84b908fe24521cac02115de2dd45c884b707290e8e5c680650d3d093e04b85eb0bc2179471f824e866f177c2f085e51dd22edc52485fd1cda2eca11ac5e1046a0a4c19b42358bc2177c1b3823486cb08744c785eb04d6178c5b88b9f166a11fc163898c846b08740ec81b1011a00841b28afd17022e6c03281fb05be08d40258dbb177908d65cd8bad0bd617a42f185df0bca09ac58f80e5132608d44cb86990e5e195c06584b517de365442b4365843a0d941d1898f12d2012c361831785be178c2ef8d9503b206c42f585e508fe2e1c03286770e5e1a3435f831713b22f0470a84b90622099c4cb49d985be22e62f085e514550c5e03485e30bbe36540ec81b10bd6179c19a835b062e058c0a588b88cef023433b869915a125a62f185df1b2a00846cd8968931f0b7c10e85eb0bc217941358994896f0b7c2f185df1b2a00842f585e515de2ecc23f84b70972245613389928747178c2ef8d9503b206c40108aeb17222dc45cf8065082211fc25b83a30cb7012c6dd43a380422bac0b180690bc6177c6ca8b9f01fe023458a80e50196196c38b870b122a07bc26884bb088e111459a8b99028e00c41d149158c6e36ea42dc65b0195164623f89e686cb08741b2859116e20b7c42d804b1b762de242dc5eb0bd2179413588578802263a345c857170d164610e83651cda0e5603281d903620e542c882df03f6215c5f984070d15215e1ca804b08fe1b0e6dd84b68d1702345d980ed145d16460258069173e11fc25b83ed82c63a821cac5eb0bd209ac200839505be0fb225cc04f1b7512de2f585e706b6279a1f6c5e5131d0e562f185df0bca2e7c23f885a86cb07640d8808d00422ba45808aeb15de0194076840705be07ec517421d92ca08740108af31772058c1a982d2843b087406e80d5004217842f2836515fa2e0425c8b43058e0fb45cd89d904a50d9610e81c1097212dc1b28395043a037406a85e10bca164412989d90cdb00842f185df15d22b845858d9b160a0b1c50a45918b220b7c48a88568b232e8c5b88b35058e1b0a25bcf1304390d9610e8365179615e4336847f03822f3a1b2c599043a15e42d085330bc21a2c10e81c10b3212e410e85790b4214cc06880dd01b203542f085e5096e28d41b2859104a6282c00e88b913ce075403f468b97022fc45ee81bd14262d0a25cc1bd04390d9625c8b9e843b00842f085e5043a025c1438253003a00941b28da515c50d962f2821d0bc2025c143825300420d944ec8af286cb02344ff85e5043a178404b828704a600941b28ee5036228f434589d981f22762345c02115fa0084585841315d201943454a13858e286a505c5990b4214cc2f18a0b171a2dfc5c38b8b08fe14245094a0b8bc628fc5098a0b17d22af45f54a3f8bc211fc5fd8be9143528f608080de946b16642d085330042178c2ef8ae916162bec6cd8a3d160927fe10e85e1050e0cda4ecc025003a020a42dca35154e0c544ff468b80422ba45808ae715be0a0402180e705490876010868b0af2259442d821d00de27645798bb901f20d4c51cc16303da18dc03f49d98bc6177c2f282df13b22e045a18bf1058e27742fe84cf17dd276616f85e30bc2179451f83ed0bc6177c26788b8922b22e448a89e714220d4c5e248b988fe2cf41638b8687db0b7c42b421d8af225942cc80210b4217842f2853307da2bcc5bd8bc9043a01a407c85110cda29140b48bb9117218dc6dc43ed90b615e44b2868b07d9228e44e831111450fb616f88570b32168429985e10bca0fb450e8b7906a628aa1f6c5e10bca0b1c5a083ed1691215e2f085e513b112de16f885708fe12da42dc57912ca1a2c2f185df172a2dc459a8ba3058e216c1ca84cf0d87178c2ef8b9f0d8628562fe8a1490b716842cc85e1173214cc5388a1a90af178c2f289e713a628e442d835303d2215c09e8b3890b7178c2f289d310b62e1c1638b468d171a2c4b28b17163916462a1859101052c7601085e30bc2179457982df147e39b46cd4b1782b601ac589c14700360202345c02115d6) (ReplayFast.packedGroup 6 0x2c862b98571163b13c42ac4b1986be0e62589c147162300c46e74b0b8532037a584c4eb0ab12c163088ade96030cdc0b74afd85660b8257dc0d301a20ca257bccb70a1a330a579cdc707192bc60b182d295df00cc10d4aeb857e1a94364833895d313f4517473581e21cd2573c2650bed2b8e360865f0c7a1b9403c800707312b86226814295bf0a642b94ad3887e049a553caa706512b460b082d2959f07ec34b8ed705ba0ca255ece87046d2a9e14c86128ddf1bbc20f4a7180aa03c413281a70169292630884cc948b184414c8330947f00bc09b4a3985ba0cd41944a358c8201d2517c369071d28ae1a282d286df1b3c19d436d86de0db42d64a1d8baa0b52304c2990c120cc24f4c61b1b610c5e0fc8317046d21660af804d1c8d1f7e08581468e6b138c21547319cee0e6a397c01f1b7d0a9604582a48633019418c443780ca1f7a21ac435086d1cb604889e88e5309d442c4635881e18d2315c0670c551c861b8851e8c6303ac31843d581220f52051c28101451c760458ee28e3314d46ec471781fa36b2041c06f01051c4e0378a3c8ca3022c328471184f63a22387c059042d1b9e0358dd080f3018403c407580c201d203dc06100f501de030807682db02340b6421f80ca087a050c08b0141029604580a4846f023c11b416f811a05ba0b8c08d02e10e76033839c8737019c1cd43d781220f5a1ccc06707310e8603383a0873f019c1cf422580ca0892110c0650441088e03282228287018c0a1414180c6050209fc063027d0f6604883d8813f022c04f43db81220f6a359c7290d6519fe398867e8c5f1c8431746658e421992360c72d0d8118a639686288da31cb437346cf8da21b3a35ec6d10d791ab636886ac8d0b1b44342470d8e261c42382c7130e091bde38986f68d071c4c341458d8e6a1632362c6c50e1d1bd636286f48db31b1436c470b8e1a1c6237fc7170e151b5638b86fe8d0f1cbc36a46338e5e1a1a2c6c71d0b19005631980148c5f18bc00a46298c520052374c0650dd1286e08480631c9528560368ebe9427025c6f54a11812e37a22eec5af0bb9282e2d78dc093ff16bc6e149f181f610aa4f3c0ff1b5d02e604980b88a0316c428049d980da361a1f3c09907cd0fae04c83ea8aab17842aa422d80da08b2115c06d0455094e04b82528497025c125424d812e09324cbc0971b1518662ef86188c2b177c30a42f58bca0bd2309c5df0c25185e2ef86168baf16bc2eb44998bc612622acc5e10ab1126e2f1849a893b178c24e44978bc6125a0a6c06b0299021e0348086816f024c05b40b5812602d205dc0930175051e035814689ff16c427f45058b621412281c5b10a05155e2f085568ab717842ad45538bc2154a2edc5af0bb517662d785d885f7179417d42f78bca0bda179c5e505e5263e04a8d80830702540c14181812a06020c3c095030d0e9e03783a6931b0f4c1d1429b812e0a6a4b4c0211d3125961b88dce922b013c6d348cd81f6399a118c06d046122ee0108b0a91730084582489780422c0242bc02115f91fa60108afa8fc7008457b471b80422bba361c02115d51afe0108ae88d3f0084570469980422b7a345c02115c51a260108af28cef008458446758c3a17da040c06b009602020a2c06b037a05740a2466d837a01ac0ac8e308cb713dc01a465981d23a3232bc1bd029701ac0a5463780d606f40ad8144862f0c5c34d45e780d606f40ad8b128b2313746e243a980de0ea225ec1c1099d12de0e084cc87db03fc21343a39c6e01fa1cac9650bc6177c2f083950cb2177c2f0816913e222ea1cacad30abe2b3a19bc72d0ce90c5e3908689042108a6036802f04510b1604a81c714790a6e2f085e51da501fe03f816712c908d60108af080ff01fc4b240cb80da1c6a03fc235177208d4065829b00422bcc07b8ee700da17ac2f48163097201fc133804d009618dc0288b2f062e2c6214dc02115e603dc773806d0bd63aec14d826d009601fc0b18bb8846b0cdc32d82c501ee032c11a806d0bd6179c1ad8163010d0b1611a80cb1dce08ec162436583fa0d92162c02115de178c2ef8b0b058a0fb21b2c2971ca90cde0658ee7046a01b45c9802115d603dc2f585e902c612e403f8267009a012c31b805116522c5418bc403031a225a11ac0cb00da3b9c11a85eb1d760a6c136804b1b490a6e07e8289055108d607e8289046a0aaa128c1bd01bd08d6010835315e1087606884ce8197032c4b241d9812e3632065c21d01962f2c0ec81c11cd907665e7847f1772008457984b9072a17ac2f182671199032e10e85e30bbe08d418b8d9501962eb474f8bf0819708d410e85e30bbe0c5c6ca80cb03b20a6c5df821d046a178c2ef83171b2a032c12881d8858b365425a429b86ca2e920ecc21d046a0c5c0e0829b066e076432d8b9283b3178c2ef8d950382032c25a80f700d228e2065c1d9036202345db8b8d17f2019420380ed0196195c3978699058a2f14010839516150b160468ba31df20b1214dc5e70bc6177c6ca81d9036202342f5835b07460a6c128c365096a058c0348b110972058c07b8069012e17ac2f085e504a10a6e04681b103b2179c2f5835b0746178c2ef8d9505362e142f185df1b2a12d40b1806908260cd40d8808d162201942bf84bd164112d60108e5e85370a6c0e080210bc217945778ee900d2)))) (q (q (ReplayFast.packedGroup 6 0x300c298806f00d6136c1e68d4f19fe05540b0873e89b7300c3b9853109ba136a51ac27b1d09206622f845310311f16074806f00da341c64a803d146a194226dc4db004201bc6a88be3078e0f346b78d7718423bea26dc3bb00de1f146a883cd09b6353a3e2c6210c4a0b52298c773180601bc03485310f8a31547368efd189e0efc62284df00d201bc77c8af91df53bf673680690a621f141d983ad188e137c77c806915fe3bee2fb812f82c2008c00b81a3025d3be60138017094a0e32736c06f00d2316661983b318693156601877309ba14c2624cc53075a312a621c5c50bad1f1606c8e6c8f3b009c00b85b1071d14c606d80cf00de01a40128c3718a2310c1d983b9075a315462c8c490a6230843e285ef0c4a2d0421383f904de1e72610c027002e2c0e1fb838c8f8b01a4621806d184222e458180d9019e05843e281ed034617da695c65d131b263442b47f980de01b43fc8d2a9de70f346864ced879a0f446bc4c03980601bc0348c0919da3ba61e68cea99db01bc6018ced09ba3a72601c3bb180530361d98c0a980701a4606806b18063ba41d9844b1816137440f4ef18dc239e46e98e7f00120502774c4d10ee53b961d78c469dc713a42804b91850208e2298c4fd172114b6298859b0a593a7e27e8e9e946b28d43264edf87c2154a76ec0b308093b56009800517193b4e1bf86870c7d2bae1cb8cda8ff70ac457547f980de01b403483b3079a307a3bec77d0ff6114c40f477d88a211943fc474781b213323a1c7430e8e207c23987f88e8f117423087fa8e871d1c3a184590e891dce3bb877d08a21dca621c06f00d601a460a844b18a11f163e2834518853b0e22587769d8308943378142988701ac0348c15058e310a75fc55f0bfd3af619c8ebb8d9e1cea759c0db019e0aaa758c4a30bed3a96037806d1d4313a42974e9f802e009410d4e9d819e10aa717c5f31c5d3a6613a83188c5718ac1104e9785fe0bd2748c35f075a0e62747c1f71d1b0a0c110408580a20212744c6d70dd53a0e06986110ae93a061fa8e7d86d60f92248c491065908261048e549cef02d405c8e738602363a738c47f02e139be0d7810902850de61bc85ac9cd709ec1124115822a0532734c1b5028539860778da29cbf152c1bc83e69cb701b4115802b01bd064638081909ca317243094ddb8c4a376a727c1bf1b1539361f084029c9713ac11f8554890312bc2404e3f860e02cc1354e3d86220cea58ec099012e2c723c1c099012e1e0c584878a96932d2403c4e3b81320254251849a9c43033404c80931c4138e615e85ac9c6f12a420046f9893e1be26fcc2b105811be604c80950982126a2e1c5c31bf11ab635686f89c63006401582168a27144c2d64e2f970e09b2716c0190056086a710c42b0801387e01c80771dc21942154c0d7019a0aa270dc2891c21386602b80b8841b082c10685ac9c2b023c1398ea89c2307f41154bdd97ba0c1c05b46df881e0d8c1d086df07b5383e08084289bd7104c1b18511074137a608481309bb3024420886c09ba3071417881809b9b16ec3004dc381fa37060df80de9b7f03f46dcc1c101bd36c66c580df012a377a6d7c15518b536b675b84829b530b4c2ec4da581fe03c46384d9b8072027a6c6c47f07b505b60d7810902d92cce07180391666062c04f4ad380922b4a6c5c0970522037a6c3c43f08f1198e1e3843f00ee198c0934d8189b206a40f84d39822e0cb2098c0630261330e02e84fd04352fee02e803497f307e476b4bf38c3a184a5f8c2a3060602ac1354bef84e607e411b4bed83862fae089814c97d30714178829106510ab607980b8854f0ab406982a697cb37b436541398c4617da099c139003604ca5f0c2d10bb10e4e1b883a887170e2c00f839297bb03d405c4bdb80ae2f5e1fa836b07192f562eb859b0a011226259848897a30c3c1724bcf82f606aa5e6c62509c92f2e158831105992f2635c8ded1d692f1e12282f8978b13ac2a94bc189420f8424b4bbf894605ec24c4bbd89de00d2242c4af09092eee148832e9773166c2814bb785fe17da5d9c1e303a6037a5d8c12503252eb635a867c975709142aa4ba7848a0bca5d2c2b305cd2e8e046808b03210ba615b831505d12e7e2188486973b01943718e791c4639fc00582209737024c07880de9733006c10b4b97894212725cac057016d2e4e1f48e2506d636da5c8c05904352cce07f8b32971b0e6c5138078971707045d04b878b62086a5c2c03f01d20f2403c4b8189e2154a5bfc3bb078e34e25bec04b016d27fe4ff85dd03e12dee07c8b7580a2368a5b8c1b5058e04fa5b7c10d0376065c0c04b698302061408c849696cb069c2fb4b6182020aa232dc03d00f1149627c865a8a4700c408781110752148c29285ac96b717e426743758c4217da1b9c37506e616b25a4ce1b04412af61638abc968f141c1d4435983522d1c1a8c35906a217da5a3c1a709c60ab40598428968b111c0a04b438c7e18cc1084b4182020aaa0e4c06b0392037a59ec03900e928fe26e81f28e1f016451f870e869b0d342fb4b39831a027a59bc4eb09fd2af613d81fb020a04fc55e866a84a301ac1284b3581fa109a599c4dd03e12ca616f827d066e1a5c594800f1dad2ca616f81b102d92c9e1318734964b0a2c155431d863a037a591c28b039a28f2585c1cd1615) (q (ReplayFast.packedGroup 6 0x307e232846708a22a2a60bc46508a2217a60ac1bb03e12af676886009387119c22889c2903306d455e463581d618d2050c41b1031010e02180a08e330ef438c4be387762f8a609c1b31ce130362508e4c97d7039c04f4b71838236025abc28b1b851226219848887ab103c1ea4b5389462faa3a2c4070e8908460e3821096a312a476e4b4d851a36825a5c3111bf929160e68a44810703e4041465181c61942547c08d0bc2178c0488b531bc22d440478b4d1dce2d2c5478b570b4216645b841878bc617940c380310bc2061471281c500fd12460e384909813186c6214c0780963982509c54d1425300e30d8df6932f0a3c4cb4c018a2218aa5f5c17b09352f760bd8bdb893216ac6ef4b7f811a023c5d24b7d8526037a5b8c5110a661e120c9c193024a205a5a2cb9f102d2cfe2cf82f296670a241174b03805e006c10d4af383fa08b254cc4eb0a012a5e074862a873b0d7c1ce4a7181ea02ea50ec2930a9e15ba315ced50c5520ce0fd8e6a904b187430b481f80b204da40cc3b70ce5203e54c855f152d1fe607c82aa8f8b24dc3cec53b12f1124608c84908efb07dc140821e8ee703bc5be44f589ea00d23a2c36107b51d0e199833105fa377a39ac51b0751196608c8495065918ce0e28bea8a63091413343a588ae11742318ab6814b007c6e740698a223a3200bc017014a0eec03580690766304c74e84dd1a0e30521abc1f71d310d3e71182208423124c0c1412f9dae1a7470a40a59d86005a02fc3ef084d00860db844d0281005e052802100d601bc00b8cf302a201a408e8c2102ca3a7426e812f1aa1005e052802100de0d3c1d2801702ae0f341e88d3b1a7a01bc03487e90a6232ac071805f0c7e3c3474f8d0880bf038c01d864b0141005e1d2879d0042029401d806f00d21fa439a815100be005c29887f90cb218fc3198e9f1de607dc10842ed86ae287200bc06f00d21fa4067801705da33b42128bdd09c5017e39a810502a203a406c806f00da017c3a28ced0ee61df41e88d2d1aea09d432c863d0c7e19a43258b711ace0d1459987431af51df601380170eef0fbc1c6477387a232f23a2c73502a203a401d806f0e8a1fe432c863f0c9602841e68cb88e8b033c21383ef02a203a401d80750c7a18fc3258e9f0f8a09d405089e700de017c65d8cb70e8706dc6ec473581d200ec03780690fd201ac1e6815719fe01d431f864b0a62028463f45318f3a033c00b873507f22f721d2c0a500de00841d2834f00de2dfc298806f019e01b40358157078e33f469481050cb218f4334842b00de01ac67e806d1a522dc46af80690fd2138c26e88191ade340c0d98b448ce719cc1e183c91af119ce6b683cf1ae10e961e683c71ad90d3e1a98eb285db33b41fc8be284bb0f245e941a78c7a01d2097c4470e8902960378069004230cc097806900de01ac60880d9019e009c00b8153101e119421f846b188a0e340d380a5094a07c40f782d110650296034806f15f21fa405285f706ae36d43108824814b01a4037806b182204140368c1f01b2008c40f81410cd63a1c0528c170302206416e82ed187e309414081fb1dad0296034806f00d6304408281410cd6192c0138017071a01b460f80cf011a02946008bdb07f202d46268c4f04ba098c2038c2b0ce603b46f440a58082063405241a7901e01bc034806b1822054c3a281df0ef904be010806900de01ac608810500da307c6198af90fd2036406780270046005c3b98743189e054c2238453077e314462284df0eee0d3c61f8b710cd638ac0d383a5182e04bc0c0849305fe39dc57943a580d201bc0358c11020a01b460f8b710cd638ac0d38e870502033c00b8b03180229c405a825d183230940fb83a4960701040c68126834f01a4037806b182204140c581a7024e0104600434f869e01a403780db01b2206460b832900d201bc0358c11020a2be43f480cf002e0b7417f8e77180201040c6816d024e199433c481981b2008c40c481f80d201bc0358c1101b2008c0da81af187e305c40cc19b05d606023bbcef900de01a457c87e90bed1d0e3b9806900de01ac60884dd088e3142339c2750ce51c661da8ee48ce709ec61145d589d213fa1aac4bb0d8a19ca1a6c355069906962af83111b9904be06c8023065a0c040c14021804e005c010812f034a2c0c037806909b7136c61983c71a8d136e1dd83ad186106960108027002e069425284a7071a008c00b813700de01a426d8c09078e339a26dc3bb075a301a0d2c12f0042033c21284a90e8606941688db4834b1df440c880e825f008462a8c0d025e036406781a502c207ba097c023002e129c6e5402189b6008462a8c0d025e1c6460184ab088a17540b087428e3301bc0348719095601ac6278c1118a6134c223881f0bab13942ea8161104a11dc3a2412f80de01ac1dd83cd0eee33fa010cd77077635dc7428e9d004201bc0358efb167e333409784e29df71ddc26d4e018b9e38041604ee981d209d436081310c7a000c03a4e859aee01bc26d806b07761ddc6794d779aee136a736c3b9078a31126bbc06f00d601a46838c110eef111c3bb4d07888a1dda606c06f181a0eec7744c0d80de01a46068c0898ab01bc7368c2187760f346a74c0380de01a41dd87190766315a5f1c3c707a235c2298c3c717a5136e29883bb09b51cfe0fd831889b7) (ReplayFast.packedGroup 6 0xd26183826b1c7e13ac2ac83d3004e17841f2803106ee0d22240c30f19550d2610985350b620af42d685b3069217440d48ae6869338fc1078349090225ac4c28a57121225cc2578f008903173c39286a51d5a37644ea89d313ba12044e7434991e223a447388f30902238a164c31d06920b223e0c43b09310d2671f828d03c60aaa18ec30704da099c0538adc8593009c2f085b1060e129c2fb837509d615641078213042a0c7427f836b07ca1c441a488e1123a23ec16487fa8e2302642ce843b006a036c752857286930c1c2758559004e129c2f083750b6217dc1098215063a13fc1b583e50692141c2b38e5505aa160468f87111a5d0c7604c84eb063a0f8c433859d087600d4036806f01b6005c2b987fd0ffe1f043e983151b09219e1f1809909d616c42f083490ace14642d682bd00462eca1a4c4a7013215cc06d803502f2137c24c431d89d616c42f083e500620ddc15e85ad0a32172a013c30709d609142aa831d004e05ec2518bdb148a0bda013c4eb048a15542ac8aa307ca009c04c8307069221cc4374349869213ac12285550ab22a8c1f2836b004e026443588670baa16d2433c3070ae62b7c069886705ed21ae1a4831d0b6213ac12285550ab22a8c1f2836b060e17842fb86270baa367c56f887504d50d26551886b09d609142ac855507ca16c418384a70bc20dd42fb861d004e02642ae899d05ee059c1a44aa3863a13ac1228555151738fc1468ecc90d713ac12285550ab202641f2802710d62a2c1468bb29517091427585550ab20f94183886b004e02641358875133b0a645d9487583320bda435c4eb048a15641f2802710ea21aa43bc60f0b5921d61838873814e03f4135486b863a13ac12285550ab20264183886b10df15a406f832710dd21ae2e683070b62189c5db886705ee0a6460f4867860e05cc0cf80df0e8f0a34135431d89d609142aa8559013216c44358747063a091427585590aaa219c18380990aba178443a83e5004e21cc18d82f702ce05cc06f82a104d6067c09c8349954a2a8c42d8aaa863b16c4435824509d615642aa88670692167c04c8307016612a465c8e3f07be09b46ee8ef91b3e3a9427e842b08090c6e18d831c8e8f219c183817b09462f6c17b8ddd0e8e2c2a43ac5cd0b6221ac2da48738ad20c7c06f886f82e60bda435c5e1094e376a1a4c099060e0be4179817302f60c6c06f802707ca3a741a48e3e90cf0c1c05382a304d52196433886508da114c43b4867956621bc2308a8490cb2a3422b886490c721ac22a846f10e5213e43a886308da115c545447788d611dc433484d909a267423b884e909b117c231884c90d72abc231886a934326842358455133926864d0845f13352966527845f14b121d6558886d08c22a0a431c86308a621d2761c17b09393a1606980d1066136b614583308de31a4c378485b8b7a12cc2198dad0bfd162e2188e8489eb0c9476182f28843108406f44f389e613d2241c58b090504be139812e8d5b1ab422046ff90b61bfc25d4f038b7a10cc2598dad0c05262e2de85bf13153c065a587338e6637624d6c5bd0b7e26b277fc61b1ce12f961498c0285832f941604efd80de037a6d4c5c51b5137c61b983a8950f13fc02e821690e337c453d845d10b921864388a8708ae2182701ce2b0db921c6229846d10e137c622c847310cd314625885ba983f06fc198443d805e00cc21e438d803a00cc1c64ab7895202bc6284a938b7e18022daca93183e16d477e44719df20bca1d2ca93183e11c443683a515612a4e55b8df115252ade5568ab708be29fa562c0ff1c052a4e549845315893bf6558845915053bee17a82f7012e3be223ac095012e0bda238c47508b611c442f4ef985720aec01a4ef3812a024c0d54ee5835603c40f94edd9c4a100a76ac0f5085536a630d8da89d870a4c30a4ebf86d60f9a2edc53d0bb50abe15782be9d7b3af43004e9f9b9e14ba74ec5b11ce13a666b883111d790fae1b583ea9bd3186c6f44abb895e2aea746c5a905e53a1621989a09cef0c443fd4e738bea129c0c18dde9c0712a47014e718bca39ca560c4b315812b262568ac89c8f007c7234e6b81e202d2730c58f0b2614a2726c01d142937ee25885fe9bef05f419384990b3a185a5dec2b10b8216321c4c5050a020e245de49bf88b626fa6f8c45508d62a1a6f4c5c50c25376615882be97bb128c1808bdc86f30ddc1bc4dcd8b2a17da216c42d0881372e02a80b69157116c4554d038622340a6e1c43b02fe12621b7c36f0e752cfe59f86169b6b06ec0df82f6916311544584da185f20bcc0e28182976f17945db4abb89622aea09cc3030271360630d8c228ffb005c3fe4d7b80623892696c0dd1a5935de018801f02690dd62d783749aeb0a7419e4d718b7e0c443004d6f839e037a69ec2931a5934ee2e485329a5b094c0198e249a530dec27f4d0981fe10aa681c6391bf1305e29e84e9182d175629e85d48b7716ec75f4c178b8e14a2537c55f14dd11a62348c168b6b116c2388a7a890310c424085b51a05341e00f821a9a0737c42e74cff804a036c12941398b5e04e267ecba51bf63ab2676cdcf0a65339e02e8404999b11942288a8899730e2410a85029957157c6e64c7f8376037a62acded1bf131461c48404989b0a1c1554c4388b22aba612c205051e094a611c5c50c2d))) (q (ReplayFast.packedGroup 6 0x2d262498de0800300040058b488ad7141c0e0806f0a4e146c6308c7504ea1e0c2b58b8b01be31c407b8bff079e39f47a2c96518dd39f604884070ca915ae28d8c750ad6070426684dd0b0a31c211ccc5b1b5e08e2536cc6702ba06b40a545198a220d7c20b83a08a2714642894a43861e244250cca1914da0c3452149db93b627ac18a8a2893b70c4418789d68ff71fec4ed42f985fe0be243ac4a310e9387e0d08b2c9897038c70f4b2d80a604da52fc69307ad296e02d813685b716bc16d8b2c9477015c7a24a3782622f6c4eac01107310be617c81c505e50806100821890330c3c18889d482a3054440c498586222612504ca09146e0c3452d4a0f9476283c1868a5e89170edc1d58c4a87e70fcc2458e7c9ee70074019838e9ee3129c33a4e3d9c7a2d2a590cdf5090d20f62cf85a90a5120e641c853110790b06590855685670acc16046738a6a0ef43394f6f899a127c24e4f6d85fa0bda7b5c03300620af267fc26d04de33fc34746758bbe19d27b4c031048a0aec58482f902fe0f92298c09701322c22079c24505fe14c413680f3016d3d8e5838f6317e93d9e77086509eaf0edc1e18f569ecb049443e4f579eae2f9a7b1c3b717cd3d862498dc49ebf03ac0748bae95df0174577838e9ebb16c42d785489eb71b6c37e4f59944e3ba27abcbd900ba3d127aac1f71ea709d41104f51944e01ea214c4d108513d3e36d86d29e9b0fe45ca4f4b836a288a7a4c0fd04dd3d1e0758bca9e8b16c4517489b915e048c44d413b827605927a1c43f12990e0602483809a1b13c42aa4c1b98360eec6864f118aca37a25a9c3e116a50bd60e382f498230184031806718210096019802b004a007418084709e1b3c447864e89893e129c0c1437f86c20f5c744837e81df012c0774f4193c60dac03f42e1862a0adc1704f3f848a0bdc17985a9022e08442ac40438d1a192c0214f3d821a044424c4ba1812e0a4c5d042238502088a600c41718013cee07180789d770a4c12943218c3e0c8430b4e3d9d7638f279cc0ff09c914de4bc853712ed3cde08481409e6b04240b7424b829e051a106c20d04952da60e282f116d13cce23e81829e6308345084f119e220a7a797c1870d153cb61b1840f07353cae01c80769e53023c0468c8490cf00cc01888668ca71b643294f2781f6021a792c3070fa53c8e274853d0a013c86102828f1ca93b960de8ee49e3f003478ec01306313c6e1f08b969e33127c26084988e130a5c11744bb897605bc72187089e2f0f8c24b4f1380ba28b2787c5110a16354a54bc275152d3c2e123823d11a93c260dd809517413c1e0dd818096cb06a45b241cb80c2072a782c5211b313c060db844714453a4620a8e909df710242258e909de3025c14780de9dd3103c1b183989db7044c10846638076198a1a0c34b068217da570c1b715c10e061af83ad070129862a78a609da303d41f880b7003e0f92761c4eb0aa935ce6b986c89d4b03a403c4e9d89e22eaa71ccebb13a538ce20b81f70e6137be2a783e69ae71adc6b94dbf82d23b6a6c2c1251bf135ce15982e29adf0ec46b94d3d8d6e0b825d3c2ff174d308e5d582451d191c460598710983f128c7614beb8a9e34f2298c2ff0a61010e072804296e303c45b846138c36184a3e0c4a30f810d6607a8358959f09ec5674bdb80c63bc21c0c43f07011cc6288873100d12f2e1e1803f00ed0a8615182a101bd184e2e286130532308a5ccc1251d692d566f78eb489eb185414984f505ee045c0c141eb83d60c82191c28d1b7d0c86191832101bd0b0616089d295cf09bc13682a104a52af62578dfc932f15544cb85329563024c04c8402955f16742cf811a81df03bc05c49af861e26ba555c1bf177513be27782130a0129ce0dd832c93b7276c5394a59806a05dc77d4a5194b211542358a50945b026451642f5839a0bd23e0c1790f812a96143828d0aa925ae275850112d62a8e02e84fe950f01145f542018b5208045434a8b8386044c0a34a57838a0cb2525c02f173128b61b58034944704140a04a1f8522094a4f7c033005e38cc4f1c65d00fd0dde1bb83e4859313ac16442bf8c720afa4eec5bf1795276e525830d143d274e187833a933b128c4ce49d185aa05924cec43b02f20f9c24e487582ea12623fdc7fb10e9261618789ca925700ec03b490b92162464186892a921324245aa88f692e7034c068832e92d713ac2ac8eed0a0115d6069857485930b242aa490986220c54486476f802e1dba115c2970455239e0328ee890eb28b418a89ee85cb0c3c3018ed105c921ce0d581cf065921c60598e3690df0c3c55e82e490d70c3c18889d088d311a44384867857a0db23ffc05b02691ff6511831513c51fee188830f13b51f4e25383748e67076c6b747118952100a1a4c4a3092d0c763998d70859313ac18e8501042613fc02e855906d60b2404c83070b6217841a484a30e2217dc31387d3094613ac2d885e10b8e159c75285ad006a043c08b81ab093207045cd47d3859213ac2ac831d09fe140402e82130692128c1b58711013215cc06d80dd006a05e42e8434986d62a2c1f2431d863a0b2427e83490baa146401385e10b620c1c31385f7095213ac2ac84a307ca00c410983771c710d262b9821504260b2427585590132036c06e828d0692128c1f1803502f210ec2e8c4cd0931) (q (ReplayFast.packedGroup 6 0x3f4194817703d905c60348c5d006200bc047809118c605fc63740d982e2036208dc511023505c61028fa118b606dc5888c6d089a01a462e8f6f006200bc08d851118ee05c4047809118c631bc149817f8a9e094c0bf8e2482e33e8462d8f6f036e2c44636844d020636bc098411b973a3c7c1d04069962231b47d08c5b00c63dbc04681af0236318425f8c65067e0814283806918e6113420a865f0dca3c741d040698ac631a401484bf18ca0d5c01180a300d231dc0b38b1118da00c400d861102e2103c6378a610e8505c60348c770ac631a43088029097e31941ab80230146081406f8fa118b606bc04680631ede040c7758e4306660b740b8847d0439158e25f8c65023631847d08c5b058e158a25fc06918ee008c01480a3051a291a19fcc65040a3e8462d81af1ede02340318aaf1dd63a1c08d8c610e16319c1638c6906ae0cfc631811b18c207ec7b780a31dae0b741a28328867f2c446368fa118b6028c0b3806918ee31941ab870b023631841638c6918ce0cfc639844d0052008c06f8205035e3dbc0468063155e197c3628eeb1c86040c01885750bf212fc23e847f18de153c7124575814615d4199854f05ba3e5219fc0290046037c018801b0c223a0c5228333067e3be45ed8dde955f3e8462d811b18c21c2c1638c6918ca0d5c0348c7702ce2c4463680310036008c01480a3082a103c06f8c7318de1844741854f0e870ccc77c87428e17158c6324679960a31ca2b1c357040a2abc5888c6d004600a405184091f390d5e102806918ee046c6308fa118b606bc5888c6d1ede040c01880a305320a4c6348c63058e0b7c33c8aaf02e21054207847d18e631bc7128569099d01a608d8c611f42316c0d78b1118da3dbc288841700d20d5c632820516b60b1c7d48c6886af01a45888c6d023631842888fa118b60a1c631844b1cdd01a67cc8b1118da105c08d8c610a223e8462d81af011a018c7b78ea90cbe388c3728b5b0ac631941ab806917fe004c00283a1027a384a2b1cfa118b6046c6308b5b18ce0b1c6348b1118da105c0d78f6f011a018c754870b0a22028c1a183310bf2158a5adcb1118da105c7d08c5b035e3dbc046811b18c2144421b411b823620f6017822c823700bc72b850718d2046c63a851d0a2e20f2557cb1118da3e8462d808d035e040c7b7844b1d2920f65888c6d18ee105c7d08c5b035e02340318f6f020600c40518fa318ca08147908eeb1d52318c721870b05be05c423e85551c4a31bc609856316b631ca08dcfa11622059c29a811b052e08a208dcaaf107a14a42d3811a9f530a2c1488c6518c6081439f4fa798d2362c6314b239f42316c011802901462c8c0808c690c8a0b1c6304f8d8afe3e32782cf0518e93e967528005043d000600084368cdf19bc4194fa3851208a233cc6791d3607ec163821e9f43319c0ae8f9f8146052a1abc2050a220d5c62f857f119a31c27cecda501bd3e6e30685ac9f33008c01480a301c2037a126c2531d2e09327b7c271005e39547b74f95982631ba7b7c02300523184140827518d22d5c6324bdb8c223dbc21d84ce8c1f183c2a685ac8497092c62d4285881a0a1473f4b6198d206d462d81b118ba044c051815d028d2d361438b6096330a3406f40078d2a3924372863d0736001c03d427f84fe08da422cb3318c1195663b8207969a319a0eacbdb0731035671188328147036406a81d518e2028c63683c310fd03560ea8c7101aa102c10341ad8dea107a06ac1d518e2230442280d518c206b47bf81bb037e2ffc62e8c69011a0a0432a48c181d60362422c0d90a0e028c63681ad11820ea41c9836918de31ac0488844918303544608c608147028c7ca4845807e072a3bec3ab1631028e0ea8c71081203546308f7f037607040df8bff18ba31cc63480eb089a028a0eac0d9108a3e547cc80d518c20b1c0ea86711c46035463082c7035a03745c8877d0dd203a462f8c6318ca2d8612a8b6091830a04422487f9d9631aa422c1bf18d1081e0e08c72840b03a406c41d5837a06ec62d8a1b18b903667bf8bfe81ab3dfc5ff8f9901ba39540df8c690376317406e80d901aa081c0fe820518c60bec16f88450e66075443f890d032a1a0c36688c11aea09a21cec39d18d53e660de8dae9f2f105c2098f4518d93e560de8c5a9f273c840478c629d8303f46324e15880e0d841eb42258792003e1d4836918d5002e283800b18e20a3c631828918ca0a5c63b806304e23854385856301ba17e42fe8c7309ba1332005c28918ca0a5c7c24009836a018c16380091cfe3a5474d800f04490026004800b1d8139be13882890516318463481fb058e08943378e6e9f2309a44624f8f83f209ec1104f8d960a31da786c14718b528e61398f0d14723b5a1cfc6db13b208c463685070a3a0e7c1de8c749edf0734308854f1ede133a705ce0b18bd05060088013028219bc11046e38dc21b8c6e98e230282003c1104f8b84aa0a9a13ec08f04fa39fa5fdc0c5018e1024203840b081a31b46378c7318ee02641c983230ad631921b6c36d17f53e2607b8da517fe0ecc01e8f809f0f058c043435386a6319a7c2c57f18ed3e0e2bf8c709f0303ac03c4f7f81ee021c0b18c669c9b39346d14f7d92ca31b239fc08f0e7d3dee6318be918b93de62be8c749eef03b41418f75876e300273ec3ef1d7d) (ReplayFast.packedGroup 6 0x3c32007c1b50521001e0008007052e31dc7c18007052e31dc0008f79001e2904636400f800e0a5c63b800f00023dfc5ff802918be081c098402983fa330a007cf7f17fe31ac1d8800f000e0a3c000829d15e63e42007c007052e31dc20b828f000208147bf8bff0a0e145c113800f18de017c635803f06be0ec45c6400f853a3dfc5ff83d30ab624ec1d88c6b198609a446a400780da028c014400198ca000463a800f000e31842908b32800f3194007806f01461a3c63380db18e23194007806f000e000463a80a318c628d474d823901be026411287868473318c04788c11efe2ffc030828d051631dc6348b610509089628a851b0ab61e2a06dcc650146000463a800f044a318406d806f0d1e318c0fd842b013a005c63b800704721a34743827e84730a9c5878f8f18be097c633837505a9089614485211cb5036e04e80da801f0d4c141800f18da3dfc5ff823918de017c63583b118da0004007823918de017c635835f002e089463b423998da0004007801718ee105c0038363040e0e6c36e8e8705560a1c63181fb04fd089620b87311c6607ec62f8b4d18c5081e7bf83bb17fd003e6368007014631c41038c6f044a318c04b868f0c8a3184128806b18b63dfc5ff82390c6a0a040074239836a003a112cc6d000e3dfc5ff8c71040e31bc13e823918c209ec1128635052329b462d427d840e31bc6368c7104fa0a0e7638c6084fb001c7bf8bff169e1b7474381fb15ba09fc63b4207840e31c2128c0a31d661a3a103c0a3013219146308c6d040e1952112c4091efe2ffc460806118ce0d0c6348b61058e09f474d8832840f0a0c7bf8bff11823dd206dcb0f161a0d346334071876e3e02007c34718d1001e0038c610a0e0d4c56e8c770a2231b41c9800f18e22cd46cc809d0805003e1a98add18ee001c630851118da141c1c98c6f1efe2ffc0078413007e0f0c1bf406983ee00f45a18f80800f141c59940018002141c42280010f06028c285850d18ee31b41468efc8003319c000800701b63bd2003cf7f17fe01b4630806b00e231a414081428003081c63b87830a6a3dfc5ff80a3044a08e4630852d05061a3c06f8c63000e0a2c51a8c691c9218f4034807d029e3e7c62d81b5058e3e5c00040699efe01a45ff42398f06028c3224225908a081c63b87831efe2ffc05182830d1e037c6318007146a392431e822518da105c11442259efe2ffc1128f7f17fe01e401f800e84530ef431542078f06028c58c417f949231a206ac2050012028c32080d482e331d428d8c768287316c0da8238827f13ac2814131807a09e41028c0100f2318431e806d0d2e028c13c8bef1802318c7788c60802f081c6328c75002e319a06cc44b1261005e07f8205002e04fc631863d0d2e04c4630829701b104fe7bf8bff0012028c09f80d581aa01f209fc3c7077631ac0618c6c826300240518e490dd2051462d82c718d20a641a28ace802f3dfc5ff80ff0146025c1498ba104a201bc00b8c5b18da36bc225807d144e3ba46378a1d0a9e141c73e839c81b3028c036851d1de238446318bef18bd030e1b48734813b109c252842a80e31e0c1028c65118231c40518071000e1c4c6368c5b089636bc62d8783040a31944608c71014601c4003871318da0ef406280c1018628f40368c610a1a0504371839a800f2ffc1028c65018a0024051828d05120a1c63b8c6118c6142c51a809d18da0ef400380d5829e051c6d7409d97fe3e8462d8daf040a31941448c61051631a4163828d18ee142c1438c63146a392431e86911ba6030409f800300f601a61e4887e80531e0c06f4023865a3172005c101163100265878b0d00622c44636806918ba045c08c8009082e1054207840918ee31cc6378c71092638942a585ad0c1a3652004c0230052028c00480df1b4a2c44636800b18c20ecc0148023013a31dc06c8c73064631947bf8bff152e141c7d08c5b1ede018c11480091f3205c457181b5160a31a204ec009013a31941148fa118b6002c6308f991ede2c44636851102fd02765888c6d0016318406c8c730012008c0148f7f17162ffc7bb8c70801308a40058c61162231b47d08c5b1ede027406a813118ee14440048c6905160a446328c630afe28d463886950dca37ac28c8c6f1b2631aa06ac2290016318406c8c73162231b47d08c5b02060304460820518e23194591828d050e050c63b8c630ce2144406a41318452002c6308fa118b63dbc0818299052631a463181b5058e2afa04ec2290016318406c8c7300d231747d08c5b1ede040c2498c6f012204c41998c77053231a40da809c866701a462e80d918e6124c637847d0452002c6308b1118da144436f4131845203646398fa118b6040c06088c1040a31c46328b23028619ac349813084532c44636821d9f42112c62d400b907a3e8462d822905123194102829518d206d4005413180d231745888c6d08fa124c1ea8c6e81b300bc06c8c611cae31a406c8c611f4631941028fa118b606dc017822d0016395206cc0d918ca2c44636813118ee144410e8b1118da3e8462d8103050e0a2c6318c69058e19bc570421d9f322c44636813118ee144406c8c651f42316c2268f6f02ff00246348c6706863b32098c0d918ca3e8462d81b7162231b4226806918ba3dbc08180a3051a3e640b881311d2a053c1638c69068e))))) (q (q (q (ReplayFast.packedGroup 6 0xf6444d8121023e27021ecc86d1082049442a42a5861e0c3445040e581ca0a921eacb55031d0f2662a8680876b094c13443a18aa216b21cfc9db14310e7607f8004873716f46fd4399876a122a1bfc2ff1e7d0dce0e08a3e86d3040421542518c460942051c4a501450d96204877c86af03e472643559c823a8a1a9c5e11e490d360718f2a807300e479d434582a63c021a1c4451d2103560cb80d48387022c7944189838606221a0c5e10bbe16642d0856d0a5e178c6f08b3b00fd03d607a8f4c867f0c9427a433386022962191c30315cd0c662e38cec85c7127c7394225844a213a166c4c51bed0b2e1aa8a22852301646ff428f835e3cda144c1c51b150a162498e2485070a0c1dd83b3075a311a141c283078e0efc62742839ada0f3462242818b8e305c75083651dc509fe2bf833c84fb10ac13cc0d1099909de252867484bf15ec19c42518b8e2f82125c5b10bed063e092818e847312841ee8387080508ae2b28b80845315642a98227852615ca112c22508be11da112c22508c611bc53d422590ba115442f422388d2218453f886908c22ab2110c0fd03e5087e7b58372843b1abc1654207919211444654205808a0df4329809e83970c3c75741c98a3a1c220dcc6b70e06120c17141a786e6373a0c1c02f00660e341c4838e82ff10142508e2507fd05c65538616818b1b7431f8399018a01da0b5c30d062a294a0a1c1070cc504c62088d8c82370bfc1228f69004e368206dc10d0305035608681bb0305033e02980b6819321ac4f240c78ab23a0413640a38b1e16646ed407385e21242038c24505fe09b2037c3f107d101b604c8db880d701ac6658157181d01ae0aa81531809008e1158554802f0b342238dfc801309142ac400787c21562002c2991b81000e1fa83ea8003000c00080fd18ca09cc631827918ee09d463080c91efe2ffc0028c6d000e18f410e839e800f000407e8c65000a31b4001827718d209d46308f891c150016001827318c609e463b827513b23182001c001019e000c5fd8da48007000c002814f1456319a002c001000e008c31e86971f42316c0d78c5d00060014630801718ca03840698f7f17fe0024051806d18c601ac705406d9ba207845f4406b83f228e2003c003000a3184003800101c23dfc5ff806100d6384a003c00101a600240518b0f161a023c048808d18c631bc62e82f1065a12341a08328800b3e847bf8bff1b5e000c002834518cd001600b8c6500063e8462d80011efe2ffc0038005036e31cc6d2806d18da3ddc5228c7680db00047d08c5b1b4a06dc63980030b0a15fc0b88f8c804700046d280e11efe2ffc5e5807d18d60ecc7658c6c800b005c6328fa118b600040708f7f17fe01843608e7f1c26239c31e8e9b000a01f41108397018d005e07e8000800f023c0468f7a80070004760800101c23dfc5ff80611f42316c63481b5002e39fc74d86c10c7a008c635800318c20b1c5c884371f4a001c283807300e2366463640039efe2ffc001806b807a317c0fe80010053034c72a40039f42316c63481b51efe2ffc030800101c2005c360863d004631ac0698da50196000c62f402380023dfc5ff800f1b49005e7d08c5b18d23e4c63082c70ecd000e7bf8bff0002038403c8f890005001e6d28000800731b41e78f04800301ac0038c71000631b403780011f42316c0da81af036e31a462e8c73012a2c2c7c2400f807e0f0c7c04007800631b4036801718de000c63680a300de01ac0148d8b18c6001c63081fb001e000413a8009146a1a3474386931dae0b741ec847d02d6008a035c01718de02440018c6d001e01bc000800718c209d410280a301aa1cfc0358fa681ab000c063cc6d00db141c1d3406b801e00040038c6104ea3dfc5ff820500c200240518319086e0014163824b1c2500a663481b90051005e0018f7c801f000c636800f18ee104c7a2400f802e003c63940178002001c6308275040a3dfc5ff8fa1028631a40018c6d00de028c20c841118ee31bc14c8e64801f031c0018c6d000208142b583a680070024051800f018e000a007c00718c2003c63880171efe2ffc0008275040a0eec315402993ce31ca001c14d0005005e288850d002e31da001c00f18e200040038c6104ea3dfc5ff82050146316c014850700d631dc00b83bd0452105463984dd089605fc16382230d2239246e9863d1cd2000c752406b9efe2ffc000800718c209d410283bb180100a662d8001000e318413a8f7f17fe0814030802918ee144420b811b0f0a0c6421b86c1000a04f40d34029801e31c4000800718c209d47bf8bff002e14343c2872d0e5231bc63984dd143a318c51a8e490c7a2e1463583ef0849003e000800718c209d47bf8bff040a028c7bb83b7081231dc3158507001e318c04b829301be01ac62d80290e7a01843608e7f03962b8c31e8e9b000a01f409e821e805306d40368c68801f001c6308f7f17fe000413a8409040a0edc31585071eee31dc0fd800f18d20a64014806d18b6072404a809918ba31bc1b180d50d361bac76b816b07b501b60db86788053001c63081fb011e10247bf8bff076e000413a820500c2002405186c11cfe2b8c31e8e9b00fa087c0a7813d1e19003e0038c6103f6023c2048f7f17fe0edc0008275040a018400480a3001e1b0473f863d1d3601f410f814f058e) (q (ReplayFast.packedGroup 6 0x13c4398869504551856309856e83b3076470e861490bf15542ab84f707c9131626288748917297404b8525091600d23c3c59d16de3c622a5c4c10a96217c3c38a3c8c1312ac2ae860894130bcc19882f3038a377a3fdca09019211543fd486b8a4a21ac04b8a5c9487142c2848d22944b178c7584a0f81a615ca435c56d0a4a153406b8a968193283c064831510d62892504ca090ffb290c3fe4aa78bc217da4c6c5e313192a5e2b98a5c94730f7c2ac456b8ad62aec51c46738bd2178c2f0807f1e8219ca548c3df1611296e61683b31855269e5f18e6d14b5213642689a6951b00c41c74a8b883a250a544cf2103923b0a53fca7f18391b8e31186e2950305546784a7f9a2e0edc68d4a738ae61552536c9650a362f1252ec5550aae0264292496f92de11944aa4673880a0fa2050c6730141296e5f18c48934f214c23089a694b3308462c4a539aaa34842868d5c949329245448a8108a22a42524ca49199a114c5614a4998862ad24afc5e30946092a4abc1790069119e483846711a91cae18a8caa88cf23bc15884670b7214ec700888d024a255a233c5b90a7629242e787250e561a94367846712be23ba233c46710c7077c431446792ae119c5544a4990c6297422d81df14cd267e22f899e849b034c1264a47980e2dec1374a4589fa2d4251fc7090e26210251ec59d104926765a888a510e11cb671d872c8cbf039c32f48b181c6366a0c1c02b03050e2627683888efb128c3be483d85fe20f21b9c0ff06e522b6018899c89db13b445846af811a1aba14dc5eb04de0a6c13640178b7a005a455c6210bad183e2ef860e867f037419f44bb836612ea140c53d0501060e00e81828287055c0a1489b879e3d5a331ce291e6111d60ab866288e311d4238478b915a119c455446f8f16117c2358ab2864f0c9c192889a855b11bc412426184c20ab2510c5c90ecd26fe4748467137d0bd67568dd913ad05f60be8a21093616ac17a4a2182fa1272485c90912151c6651082668ce719cc38c8c450782313a51ccac9159928de69e87368a7714ec4ef4a31862224fa516c5b104ed28ae0998000944f117c4a644f389e614aa4fdc307049522c61c384fe860b129c312830486ab0d5403f40238462008a337c66f13f522b645888ac865f07141974a219b9609aa50cc48302c9263624f85f68ad715ac5654355931a0d524fdc94d08b6254231ac2670c6a09aa4efc93108aa24ba3b3c49f0ecd261617f8c2290ab12a442a448b87c6154a186c56701bd05ae18689df061a05ac510430d89160c344c289fa90bb21745c049e5908e117449841918322121a4edc1e701bd27660698daa939f05cc15049ab8afe30ea4cbca730355257e6ec820f12bd0e762e2839d1bd1257e6ba870890e70c1c059887290830c1c420476f95163b92308c76f0c211b763b786dc8cf31dbc33c46718ede19c21cec76f07390a463b7829085131dbc144406d8ede01b20c1c76f030513ce3b784f286db1dbc1b648e78ede3c4a005c76f001500163b7800486431dbc19048c18ede2e82238c76f08e10a863b782a083d71dbc0f548a78ede3c22199c76f06651cce3b78732914b1dbc516431b8ede0c6a210c76f0841228e3b78ef887131dbc1c448a18ede393a347c76f0d1d22763b78d8a91371dbc6d8487f8ede2d5a436c76f173521a63b78bb290c31dbc58542c58ede0b1206fc76f01bd00d63b7803490bf13045e0485d92ca14ca42ac76f01662d4478481aa909f0ce4119829d1c7d21162788996908302cc136439985fe0e6241ec2451d1a0022419c83305e23c6a419c3e1000e155c2788b04903f2f045a985a70f0d1e2e546845515091e1e25083e1000e2da424d47838ede19c478b80348a97127c26085a70b36125c2a5873c8efb0c045e745258ede14923b3c76f09821be41ce873c8e8715f419c473f889a1bfa39ec4c117e51cc62b28e508e5b1dbc5ee8bbf048219c2394c76f0c56091400485570b520be4005471381fa3132322c1010c891c2e6b58d270a1a35a2348c69119f51c2618380b304dd1ba606080768dc7171c2ec46df8aca34ea304cedf0b4e2f021ccc5e5048a2f1c17b85970b5207342fb8609175502860508c571ade35e2106c5530ab20a4c10640a181420e6462946dd812a31fa362c7c517850756729807e805307f40278028801b28dc00681d48d5f022c0488c8a8d2b16b41bbc48f06ed1a4e17f82f28d23111c2258d648d1b019c20b8e7a899f133c26446798bc616b4338c43b087200d2267c4cf0c3a1852337c45508ce257a32fc04116711956027821a884f109c114439d8c3a20941ce84e48ca7207c52d850287f70fec5ca463580aa086a13dc1fb04f608da27cc4f904861552315c2ff048a09aa308c09716f91836223828e8aeb0edc54b441181a210aa152c411054a22922b5cac115ad00a60148da28ac7023c0458ca08ab70914761452f86de32aa296c445088e33e228cc0b31db9145e1f08b8088ef059c23b421d843a0cea28ac1c7030913d66fa8484897f2a945a0448b930a28c2241c0f71ccd11de6b9833a88df06fc0b84469812609a2197c299065d118e19d8ec51d7110de0ae81bd07b90f560b4812507a9109e2b38b80884b26ac44e8125139d104e02e8ae88823228c152c2a5114e0c5444f43eb81c62cf21eecf3903d90f6e07881ec87b3) (ReplayFast.packedGroup 6 0x3340f0c78b147d074625b87c0819b02cc25483070d16033415e829b042a084c27e871103ba07840e882a101be38fc11e833303560d2c018813486970c1c25480b30d16033414d821504260af427e871103a20a8471f81e101be08f419981ab03ca16c46ee80350a3204442e84333903e08e44ab43238bca34b4702429b895202cc38483070b6207741a885a1053627bc281802f0ffe06aa15ec0cd0d1602cc254830709de13b41c4869f00360c8c15e834b0665033604c80cd03ca1a3234fc1d103c213b41c481e5042a13bc34584a90b6237743468e250ce205e4504468d885621c2345c4a90b621784298835103c2074471f823f01bd19ce5cc86a31be61ad45cf87871749176e552871887330e645ee452b860e029c7a4447788ee047475a86a30d4a1ad4364884f15f911de25480b3060e11dc0d54367934218020dcc4af02d206e21aec96112da0d062288952858f0fbc1c54297963a0c32116c0f71f0d075651888f883931524362414589260f9207dc01f01f608d400f80fb028a177c2f28341003e00c401983d3114a25a41d687e2828b007c07d85e30bbe0d740188033052e0514773822d0392285472b8e550a421b0c598850711761c6c0ea80dd0fd2023c2bf8e931c0a225c346868b1b2a1f920a2c2350bbe17842f2803100661afc2958b3b1d760d9c34486c31c0a1a2c16f814513960b1c34f452b846a16842cc85df0bc2179445d880f0a660dc41a0ce1700fd0a5e2d085990bbe178433b8297068222ec295880e852f285472a871b052e15f445d40fb8bbe17946038da301f638343394567975a2ec2238c6210bb10c6e2e385da81e713ac65c82ff048a2eac548847111462b7c18d8566800f13ac0138245027e29b400380f2819713a429e85c71d3e032c14b8dcf182d26ce2288930935f38e40e5498f804e0dfa231c6ad08c521de7428b248ff7306c1e683b318311fe64d789b28f17085410980348d2b1e2c34a468f91460bea021c1f700863d4a143c26d04de0a1c3fc466f8bde0a9c767868f04d9172e04980990801165617f861f063e0e341bf417d8e76072a054c3010946178c1f087fb16a605f42ca85a709ae02a217cc2ff0bca16c42a384eb0ab6091465c85cb08e2228c14c8bc705f219bc4c7887694a30cac03f421f843e373a3a2c5b11b111bc64ea86f10e8928e628d83a6946f361449749d5880e18c2177c2ef1a7110f633486db089a10544ea8020840710f41014691837e07046c0452d8a5a1a424f9c9f3035528ce00d8a8c86f30de41f24a278516300a504c4a30ba1280e5dd8ed904d51c4e136871304dd159601880b30472159230ac6151bd10e262778035042a0e224fec5e3094204e24f9c1bb0441271e09289c6939f16bc2ef861b1b2127162758aa8938728dc300448f891e13224e0c4eb14e526862ae899989d63b7a011c1fd0045257e452840091c30f8c114487388a2119449847df8b7a258a28bc55d0a2d1dbe3ef876e87bf0f7c388486392ca3b2c201446b938a270c4e0422b84561154235893090ab0c342aa483d800a2972419c24100490ffe4f883fe88d3025c23440af895202bc673478384862102054cdc70aa61564054861080733b8401c46078c0e0c043c146078952178418086071b9a1fea303c17b0c0d025625187c10129207e6bd832c871b0e3431547fb87c2307a3c1c4a907c22d4c0be84cc8d5b00cc68346258c4a0cca34ecc9b0a2232f233ccd670a223492193c2ff048a01c405880ab0b96024c451832708e109ee34e827a871f02c41c746099ae218245a5466f848a2822312c24908e1151e1f08009107a169c2a3431b848a2e9c5f8831a8acf091474e85671411005e6c186a7002d04ee1588df9059e047409d45cd860e21522e5c4f7147108362f0820c8aeb3bcc3994565895221ca04ac0950f05151e419881e8a2710242ba437f848a0dfc59f446387ca002222fc0c712890e3612289cf1ed90b9e7b58378812b025404c849a85c30c1c4af42bd8b6214042d085f6818f19bc0638863118e031c25385e10b620c1c7b88ddb059208fc2988868856f0adc173422b944e24ba063c0c71406031c54e822b0a7616e42e787250d4a3614063888c8457031c477416b824a1ab46c240c7818e27f423589f2818f19bc29d85cd1532151c09f8de7071a13ac0b585b10c4a23844cc830301e6117c15e80c7045608cc2dc85cf0e4a1adc35282e11b0a11ac45442e1953e0b84519416b88ce2a642e6813f02d60e1c27589a1197214c429d85b10aca144c5368a510ff6118a289c5e107c23b7c0038243006a19c45cb81170cf2144c2e54565951215942a34a6d85fe091406346df8bc20f8476f8007048600d43388b971782045c7cd446f9ece0faa0b5c6df08ce04fc4d080f30a7605ac528846388c611ba43acc0716f609a2079c0f300ae01c236fc467153213ac54b8a6d10ea1b7a4cfc0f716e926664cf899895530f841144a9788ce2a642e6854689170c34245445f8c4a2632165c1b7059505ae064845f02d5269e29888b2916b24dc42ec3a9134d1726278885c8acb13ac2e4856510b922ce2b480de84c3015413048758aca3c84686478784660f4c584460787c2128478d849b0b4e181c76f47318f0e1d9a34ac8b5115e114445941519a5e338467b8d1f187205446a1451989521462115c5c90bbe))) (q (ReplayFast.packedGroup 6 0x1146788d151a360efc01f8cd1087e259453d84471a3a29d426c83fc808b06f458b8d151a3613441278c1c807f074402d8d1502b20344022810d1a02014c12a8c1d007e016468d807b0c7a19a4306827a80b3095460e8045019e345c02d8d1516ee2de404f840d0a463482029c111021e00c40678d1700b634545bb8b79078a05b2022c05b1a2a00e402283c7044101160ac80451a3a137468d8dd7183a068470f8c92808b014c68080d1007218346e9864304420114068834d165a324a029c06301b2347422381b7008a2dbc06a813302be307416e847d00721b7409b827102b21344068805300b2324c682808b069a038c31e86ff0d2e10645fc81e11a41036602281c70422036c68c847d0266016c68a815909a213740af8d1b0de23072067c05b1a2a0eb433680d919e1016e0678d1b1d96345c7038c1d0776033c68d8e07183a011407a8c931d96345c02d80d1069a18f43348137021604346788d0108960a3a067cecb1a2e01140688039076606b43798641034634640678c93069a0882067c3f5019d06b67658d17076610240ac84d104aa3074075841e83470ecc73c8ee9089607420d0c0d1079a312a0b6c51f1a3d04260d68646813f056426880d11e8e298c31840458342375c0228d15031605640cb81d303ca34040e880d1035e027c26e8d1d0c1a19ac7218f3508fa11fc6c98d18813f307407180610116346c084809f0812101c1268d168213307407186491b35027e0d780d10cd20cdc3608a1b02da09c418982dd0652344a022c04501c6088a022c1d103f6111c68e81971a0204240d78159008a129c0c58b77013e192419b816f08fa12f40d1867483f701140c581fb0c9e027a0fdc0d103f509ee26e8d1c83f7065c6e981fa84b726fc23542558072216203dcc1d01a201ea0d0c1a11925088e6eb8c1c82b316d44f484b702b23472110c859183905660ac8d151bae19b460e8cf1078e111c49841598072016c7658d1702b23474222822082b316d41118ecb1a2e095468d83b31262112c0ac8cf084ab27a413e422192620eec110424f81a23d1c32386f513aa09364b28d1884773d6c23d42219b4630720d8c3bb036107ee1478d0083633d641a640d181a206c460e41e18526343a0d8ca8102ae19b466840d1829e021e043803981a2034c4368c9301ee30740d880390ca107463368cf0836715fc69041b181fe346c0d881b31a3e0f040e841b3836228e40d88d21036607467658d14836703fc68d83c3183a03e42bf8d10836303fc07b8a7e82cb16bc77f41318b820c442af8ebc825716c46c7411f8166303408f83e10bc63b7c27c85570b4e16a42c9859b047e3c6c095836d04dd04be0bd82450731047e0bc843b1e35040630388d481cb171c2eb40ab910a238c08f884880ff227430884ce805315cc4d3856e8007168465c80cd000613b428084ff00523a2c1fc8c070e36225c2c28676805317ac0148da316f6034c127826a8053178c2f08e2506a9000e2f485e30bc217940668029184a000c109825509fa096c50f8ebb0806101431683d31bc2106c46689691cea1f8c797871b0d3222ec20b80450cf60392001c029019a061c54785eb0b42140c1c38a471e5e000c695826e800717942f08c250d7e019404b85e3000602ac1fc825700fe215c44b871b080e03b413a857f11761cd443087e911720d8c09881b3124500a62d085eb0bc61784014826d0a06099c00183a2805317ac2f485e30b4216642f080cd09fa2ac40b2802904d6100c20285791bc2040446688bb0fd2037c3228f2f0d860a2c35f85330d12144416f8e5c805313f42f185df019a00a471388cd1b2a01fc3f18f2f0d86215c45c8e5306c204c435f827b0dd900a605580cd1d1617a427e8ab107fa00a40e88c070bc617846f08e7507a63cbc361871b112e25a472c86bf117610240fd80050d120b7c0d8812e80530334745822100520782110c55d0bc617842f484fd07fa378406685a10b3214cc1ca41e1896a1c6a0e8c23b005222ea0b2c165006206fc4f141658bd213f455880fb0f1504ae2548871058a125a066c0cd03a2059409581e1044505960b284eb197214c43c58783006905961c383de819b07840e88027019a159428c40cd860e12a405981ab0376074429881e10bc213ac65c85b1154e009c06681650c4e1b7c4cb8d39023216b43028e4b0e660e920f0c1d10a6216c418380cd1ee20b2411f886882cb0c1c25480b30356074429885e10b622a9c27580cd06a60a6c51f81130232045c24185ad0ba6059411141d1819a02cc254830703a2073c0f08ab716a238dc2e58387044206ac51f82130f1605dc19942399d9a38fa110c1d103c22d441c384a90b9604ac14d41e183a2076c0ef842a83a302cc25483070b6207440f080330062007c11c899d09c6179415e41e183a202cc18385b103c2138c72289e283c302cc71b81d1156e12a42e581e303a60c1c2d88b93144a137c3e0872d0f1633fa0e8c0cd016612a418385b11c420d2c0e885df1b1e146471281e1156e0dcc27783890ce205e43e084c50356182c11081f3021e093471f437396a2033427e8a3e83c303342548e2106e61f040f04519819a00c400f8387158a07cc06e81350b990af609a899683a30d2c15e84ed03a10d2e43880ff0d1907462548e210536074471242bd819a34245228a3e8537) (q (ReplayFast.packedGroup 6 0x1ac409c813b140d015668b84451a3a004c0de800d1a32103c26884dd1a360ecc0298b171839014e01f8cd101a200ec07580528097004c0de804b03ba052a025c04b1a2e111468e80550316004c0de800d007207cc08a814d17da040c02c84a3093901662228d1d0886112460e83bb007e334401d800d1a320d8c033809101a2131c2c889e91a36096c07580770c7a18fc36d86291c563cb427382b5024e163438f845108aa1a8c358813b142d01560c58b7716f2137426f801116ca324a025c5e70027345c678844b001a346468b8363081e0154009402185e2287a009c00d1a32345c6788363081e004c01f8cd1020a019c04880d100723d2c6898e671a0a011c1eb86eb0c5e07e44508d0e802733c468b800d1a3200fc66880d1183a00ec025802100263ba2010c03f19a233c4082800d1a32345c1b1840f01a229fc4f38d1d0042015652f866a809733c42258d16808b003468c80d11e8e18f4020c6d11c29004e37086e51ba6191c3748a22801b003464980550096004c5eb8d14802701140c58055002634040208d1d007e3344083800d19260344569805b0cc1011602c800d1926015402580411a3a00fc66880d1007202dc1f883f51a3634541df84d3087e018423c8447008a36f46784061807e334437e805b8cd20d140364059801a324c02a804b0082347401f8cd10072345c2228059016e0fc41fa8d1b1a2a0d947a7838080b3010468e8d17088a015401f8cd10026340408380d10316016468a80631a36027c4984055808234740098d01001a324c1e98039183a01d403d80e91a3634441f8896504c2345c1dd8055031610a402d4055888a00fc66880d101ea117c68a843f04760d0a020c03f19a2003464980d100aa0fc41fa8d1b1a2a018460e8f470c7e1a1c1c0804080c301540068c9307ea34541f88d1b007e33440308d1707021b4c36d8efb00db0204678406180aa00346498061016202cc1fa83f106e201b468d81c100de020c39a81b31a2101be01f8cd11a2a10fc01c8d1f0a0a27fc29d8ab880db00e47334061807e33440068c9300aa0fd468a843f00920fc468d83bf0026340408380d10072018405a818b15a6199c36c838480c300fc668843f00920efc068804b183a3d1c31f86870709015601f8cd100263404083800d1926034401c806f1a2a015405d80b901de062c00f8c1d15a6050c1f28661018211f45804055807e33440378d150092004c6808107011a00346498039017a007c025805507ce3074682806100da09c411f8d0f03f208dc34d862f06be010205ec06f1a2a00fc66880131a02041c0068c9301a200e405b818b15a6198419b81a9017a0fa4456847d02de03040d7847519e218dc60e40bd860e062c1bb8d01013200e45bb8aa700da070426f823f1a1e2ca468988610c16174442f406f801a324c04c803916ee386402b836b07e63afc5ca8307154e0e4403681c109be392c45984cc802700346498099007202f468e8493038e037c009818b04220614017801b0062045c05a8285174e08f417f88610516392c31a401380de346c0068c93017a34742498e811a2a0efc01f8cd1087e01240e380390132037c06880bf19e2041456986610cce1a5c36d86d91df6345c5a4837d002603640cc851481b309c416e82471dae343a05fc0bd1a3a044c37340bd801a324c0cc80bd001a324c1e9806f1a3601ec01f8cd10ee60fd468a843f110902f60068c9307a601bc68d807b09a6102c01f8cd103161dcc1fa8d15009210fc1df80bd083e1bcc36b8384817b01bc68d800d1926062c1e9807b0ee60fd468a83bf007e33440248ea709a6102c0b380d1017e02f40768d1101b6095c7458cf11a1e341422381f9059610d40c8407b983a03ac03a406f801a324c1e9803916ee2de41f8806f1a3a01ec24680d903161dcc5388c1d00ea03a4688835104c6138c60a40d9837601ec246803f16f22ddc01c800d192601bc68e83f107a6334406c8773016e29c407a8dcb183a01d400d8d1508be03a40c0843f115e344417f83751c1d03660068199192501ee0068c9303323b42037c3f10132124c0e3814500de3b44018801f09ee067419680b91756135c45984ca801b03440738c1d12ca345c1dd834d001a01ec680400d81ce0f4c06c8d1d092616441e980e701b234742498c1d12ca345c1dd80e31a3600440c58edb1b8a003467840e792ca345c0848d1500c6346c1d980e68213345c0438cf1007e33441d6810901ce042e4f38d1c82130d146ea834281cf345c01f8cd101a2346c00880e70316063468080db19e200347b08d1d09a60422006c44b0812034401c8b7709a2042468e849300da137c10884d90a2a09c4018800d1c4a06d455382eb1a250426204843d0ddd036e0dd8edb1b9236f40898e891799021e0ad808681b3307407180759a3200fc6688c1d0076034403a8d1b079a134c205805280eb00fc6688c1d0076034403a863d0db6036468a83430081036601c805e81ab3d6403b409f876601064b28d1680230044068803f19a2010468d809f183a033e01c8b74813f0f3438e40119a3634541df8d1b1a2a034401f8cd1150e193433280e7087e2b4c008820480f718fc325803f19a20634458406386d601443bb405b807e3344083841501a2111425d847d1b26345402cc3431c062b4a022cecb0089014e0848076808b) (ReplayFast.packedGroup 6 0x13ac2aa89c1141e176a060c5b90e4e02fe29d85ce810303cc0438080817b0c5454940bb894e27ea05cc0751096114c42440878c3e021a02cc53100b101560548054816f178c19140a98152181a05ac1c505dd02c61b8865d0e410286278886a80eb02c403a80a10c42129c05a893f0bbe24dc4fd88c4816b02d448788df00ea077c0f2884712360acc091892e816b02d405080750c3624b418085e5025624da05ac771118a24b449d80f3126d01d603a893f0006246c44188f903aa237c4978d850d461a946c186c904be35c2001c0a10006094449c893111f2220c46f8075127e157c05a893507361cdc3528a36816b07a4001c0a10c46279449a88c5060624dc49680030e8902c649a89b3125d01d64978075136624d203ac8df126e220c009893300ea24b4462893b064e24bc031890e80eb02843b8820f11be02d405885c5126e23e40248dd912721a8c05b8935017222ac27e892d118a24ec51684a50102099403a84048173028400989330df61a9c2e082b105a2211c4988433027a170c5de82cf0616143c6c084ab089d02de47c8dd90d4a1b24355870d0562028405b891b05a2279205bc2bf067a0c2c6c084ab0b061352058c93f11be083c05840b591be083c05080b113d224fa058c8f91bb21a8c6c180a10ee217e44628937127624b402480f312721cac48740a193be24f2024cf230a7a032c2768048813f0ae431a408786060c7c4c7408382d22c845e84081819a0be2035c5b11bb901660048006807f00444c140139442004a01cc69d1991006e5838be707622f62009c6f90026006c0cb8f190b3a00fa00dc0130e62004c00d849f09823cf46eb86f90c3a0b343b3859d0b36125c78c84e51e72229c1928619116639f439786530a8222d200dc49f09821be41ce40138036004c01c84c11b02020430e8619104a167478c81bb0df222cc2338ada8073004c26088250b3a3c645f6861d0c32127c24b8a1d1b02006c04080d303ce03dc16b822f0105004e00d80390102130424f81bf0026034c07081e703c603fc07b80f115f6370c0a38059074e185449b854b0716150c05040598102130424f84d108fa0b5c043873d0b3a166c24b8f1907262fa460888d11756119c02c83d90116337466a8cd71996337c66d8ce3081a01aa043c56f0c562342035c273036e1cfa009c6f9000a06fc00d80390102130424f873d0b3a166c24b8f1917d201ac14a801303da027c46885551c7e09a435683e680271cf42ce8f1917da127c26084970726166c6f4801b010227440b1855508ce25fc29f801280d71be406f40398df221fc07e84c10c3a18641468086803716c404084c10c3a127c00d849b092e06ec2ce861702e20bac4c6401b8102130430e849f007237a439e86190b3a3c645f6806b13a2077c30e84e5114e0c94783801b1b2d01ae26080390102187430c873d0b3a3c645f48ec3037e178c03580f703da066c3a28e4707cd01ae04084c10c3a00e430c81bf0e7a167478c8de905ae2fa4761846717da127c2f183dd00d627ec429409f83320f6a01cc4c10c3a127c01c8f39010f1be426086dd000a28f478c40398102130430e849f0bc6034c06e8613007215a42ce859b1e322fb404389fb03da0b542728e7d1432140a043c4c10c2615a4040846711ad020e2a0853702a1020626086f903d636040f4822480f714f40724077894a2eda03ac6210b8a1374156406f884a0b0a036caa30a01019e12c8eec80c705a4339406192de24e202dc5f70b2e0bca02cc3d9145500262758009042608547b483e3006901562f185b1019a0404182846680a70494445404b894a0dd2024c5d51e460a0402e8f14808b128c097404180ae28ba01fc8690073130439e82991049004e0098f0f14a500462af897c801b00340208d1500260f1c60e400d8072346c0088dcf003e00fc6688013183a03445bb8b79001a24ac1a680e9192634441ac8b271cd500360068d19008234541b0803f19a2004c60e803b1da500e60068d190072010676580108027033c0098d1b001a346401cc03f19a234540248361077e10fc1be80410da5004e7038011002633c40de815b1625004e68a800d1a320d8401f8cd1087e01241c1803f19a21b4c33483450215004600980110072056c79340399a2e30741dd803f19a200ec01c800d1a32345c0688f511dd100460088013010e29fa008c045031600446498d1b0026014c075804a80a7003468c80391a2e3ba43728647008a062c0088c93002600fc66880d11256012e0408c1c808b00e40098d17001a346401f8cd101a2011468d804b1b7a307453f803b01d60352025c01309a2021c0228d1b001a346468b840f183a29fc02940458072004c68b800d1a3200fc66880d1008a134432b815b183a06c41dd8c931dd203d43708d150daa361a022c0390026003468c8d1706c600fc66880d11b7a307401d81b10776324c06280f50d0e0e0468a4039802606f468b804b088a347402a80451a36164426689e90d2a06f4006803f19a200e408a814d17da006c6808b97031a02dc64940459a2e004c02580551b7a30741dd803f19a200ec01c81bd03de07c42218449001a34641b1840f00ce02440688b79008a03ac0298d1500ee116c228863d0c7e1b6c3258e2b1e5a05345f6801b0206340431481290cbe139c15a8c930b1a1c7c1fd8e6b0d46)))) (q (q (ReplayFast.packedGroup 6 0x23c0b98c85035609140e78d771c490286053802300e20594183802109520234045808f0142321464681ab048a08f45308de1191e3224198866d190e31e42fe844d104d0286038816501420bc46d68e3e814320cc0bb80a7004601c40b280210142034c785884111ce02e2050c177014e01c418388a7133a02bc389402181120244045808f1c6e328c3578729048208f40108571196633146ce8cc10bfa20fa038c0710122022c053808f0142328a038c0710143091440540718046029c0e18173014201c440540a1816a17942d783e906f218ac2e28dac80e301c401389851cbe118a011c0a700460114044817b011a023c0458c85047a0284044877d02f61abc046808f0116321411e87331aee0f9a050c1650e6612dc251830702f61df43e084991d9216ac137887f1d2d02563f380e70f71008e01189cf019a029c04a817501420c1c04480910116023c1f0811f1c6e230465140a18046033441b4095811a022c04786af190a0f845308aab191e321c41d85fd0bf6023404787e105ca1fda011c3070b5e008c30d8a248047029c046808b011e1fac0118c851556043c6434039903220d2011c80b02f2128c05380890142034c13c80230b4e0d2404a85510221008e050827901a605e40538089022a0d2404a83e30112029c25181111bde034c2f1852b0f16045c1c980230a8600e208bc5af0b8e082418c4111860e09b41358ec913e502561a483e30bc6128c18385af0aea04b404a80ab048613e46cf811104d9045618380a702ea280c25185e301120244045808f0b3a16ac24a8ca3196633041218671022604543b7812d0ae904562d780910116320422681a7196d044e3f78827061e1f62050c089014e128c050801f02ea0c1c089812d022a048408b855482430c1c045808f09e21e14090826d04d60ea42b18ca91c361444648412189460c1c08bc23f0ae90456048808b011e0a5c08a8ca30a9a08a208aca611b3e09aa050c17902ea0c1c0508115006a02ac12184f9154a0a5c539411582f202840ba803309162382089c17503e504462e38290814f029c30d8199151e04362d78b6482172dfc3dc41098fa22dfc3d640a78166042c40680a7100e02b60468091011e04243f540a7860e066405380ad016602244058bc7048a0aec41e82f68217042c059810d0fd60234047880d0faa2f4435e873b0396200a087c80d061e1f52086c0451015042e059880682131f5440284f517a103ce0798353016e3c92083cc99198e144465d41039a5a207a05bc0910116023c2f18a8f02062c5405b8b1e820738d454740f38116023c0798a8f1d5638d458a40f381e61f4a080c07b11a103ce0ef80f281f71e4c2df82e481e70c043ba87910e82048c0738794816f35ec05b40ef830e2a3a076cb9f0e022ec2074c0610f19039e5e48b7e81cb02340488b9f1afa204201cc7850116023c01c80e71922325450e8509193900e63c280e50116023c6538a1d0071039e045850b0a1a32fc2a7856281cb02440458af7192d03863cc81650f290366288804281af025c04c80d7058103462f28a50817310ac5a840ab9dee09ba051c83311a9018603082d10172028c23080748147253403082d101720216236807480c3021403088e4810b01d40308085108611640f488e8810b018403a846111c9018607380e101ca12cc3118db30dc6150c06c8d990146021406880e100c202ac29a89e91bf21aa4351863b1b0632ac395830b01d203ae20d8a5900e903a62af8587053a0d6c17e83031bca264c4e2899481cb188c37180d91b32028c6d9808501a20184070855f0a6a24c452c841b01ca1aa4351863b1b06161c655872b053a0c2c1ad82fd06062642073c06101c216ec39b86a501cb03440558df881a302ac03080d901461b8c6cc80d111f207940998aeb11fd034607280d111f1039649880d1141a119450240d188a60342051c0d9133e188c03a80d90dc636640f485d90b32038c0518a5881c701d446784591195038607089e901c603844f480e5158e114c4a840e588b211944a640e392622a542288a8481c327a40f4886481b3188c6d986e30a8627a437180e100ea02ac24180d881c301d41d384da81b304fc01f856d1a9a338c1e38dd71875028e21183f70271018637180a300c1035620e807481471b8c31185d901aa028c550845314ed028e37186230bb2028c4d281e908ae214206aca9b0146268a055c0d5129a036406a818b015607a406dc95108b201d206cc0d901aa221206cc0d503ca07744a8845d1091035606a80db03ca21ec09080d881b7035409180d983d202e206ac0d511ca048c09280d501b2221a06ac0d508a223a206ac1250246035406cc1dd01710356228888881a3254422c89f4819f03ec4f140cb851a289a001c34108b2000c067831508b612c42de80cb0e6e31442ff855d13f213ac4cc8555178a08cc4b289f702d236fc38386bd174a26f460b89ba8197000c067830f08b61a943818dbf01a22e6406540d18e0636fc00180cf08b60b743fc89bd137227f44c340cf9d5e1cec36787370372116c228845913a6032e5278a7d150627f44cd4003800626bc0654003800626bc52a40038316116400140cb819e062c06584591499032e06585c70a7a188c2eb40cf88b6116453c40cb8196116453b8c510e6e1a944db8b9914e9032e22c88a8818b) (q (ReplayFast.packedGroup 6 0x24401086810cfa37b46f98023000600143ad87b5102604946fc87c88043000c002808d011600c4010875b0f6a2ec44094031800a03a4046808b0ea602543d64021800a1d2404680910042008e5cf848708662042010c7750e0e1af4010878d0b5e0234045808f17621ea46bf87ab05fe09dc3d740218006001404680910116008441780230ec5008601080390062000c4a88829011a02440458b9f0e0e1a145d888e8807300c400180e9011a024404580390fe2012c5cf87070d0a2ec43d6404b81d21fb201cc039006202b40538811015a029c0468091011e2e7c218870701061a14038804a815b1e343108003102602b42528804815b000c3c685af176e1f6c3da812501cd029e046809109121c1439c84b30866023c0418b4b1e06216c185855d130a1eea025c78d000a03bc046808b0096029c5d887ae814f1e3400280ef00962002038c2ff0fb100e60018039011a02444168489104500e641b87070d7a1e34310800501de03a4046808f0fee2f443f082ff0e8a202a018c0050ec200c438280388063000c00280310eb500e6002874f00421d74074875300061e3407786bb0e7201c46b882ff048a1574025885e8063023404884890eb10086001800501d200843a987630eb600e43a7402180060234048808b004220bc011c1910866209a010c003011a02440108ba30cfa37cc24287b51026049468187c88043000c074808d0122022c3d687f1090a1c1c34280948007000c01187b90046004c01088e8804703a4046808b014e008c01887ed176204941e44031814e1e34056861b004600c42d780e917461a043418ded0d9a37646c2833d0676083c14e830b1b021f5c17f8bb716e209ba056c023014e000c5d186811bda361440d4023800602b401188351036114441340238062000c3f382ff0f1a00140778022815b004c3e587c308a21f1a053c0050e9100c6001800500621d8c009875d0eae0014050c4510eb100c6018808d0116028400988e9014e2542050c003011a022c40d80a10d761a0c5d887b88143000c0854031974619f435a8b7f00431ec422887b2800700140748021006202843a980ad0a8e1f4400187ee815b028407487ea814f159c5bf40a1811a023c0508ba30cfa1ad45e88d83004201642a386090f7501663ea80591011028601080050142151c3aa40a1800a00c43a880710eb21af40be40318f1a16bc00280e9011a022c01887530fe6188424f8bb70fa21eb45bf86bb0d0602565d887ec806300843c6800501de00c417f85470046201a018c021000a03a404a87510fb21eac2de80a1062200c2050c7d5011a022c3eb8bb10cfa1f746c18366812b008404a80050e9202340478bd10d7a1cec35d868301162ec440086090f850256046808f17a21af439d84810f0a00843d985bd10de145c3d74073841e33f2038c00501d20234047875117a21d4a010c0e900420014046808b011e1d843f087f717a21aec341819311dd0086010880a8047127c1ba402181d21fdc3c684a1000a03bc17f83750042008c3b08831174619f434286831b061c5436685ff04fe1352011c5bf0f9d0086250878d000a03bc17f8375106212c441140058f1a03a407980050046008416e80e080471dfc010876b00461dec3c987a700730c440468091090a3adc55e4023800a008446a80a90f31001601080050046023404787970f2a03ec3d340318f7a0c3c3dd4023804200143d187a709621e7a002c089004636046f48afb0009008e01880230042186c2d780390bbe2d940e140398c3617142d781d90a9e300c0e6848f0cc500c60118f611b02184c0e2832880470084011861b0bbe0432011c61b0b8a16bc048808b011e328c35781d900463604601849114260832011c61b0b8a022c048808f1946076435785df0b5e2844331820b00e633047888df10c6632dc640844d0ef100862d780910116023c0538023004201c40188ca30d5e00e46c08de90c26295c05a802f0232183c1294039814e00c4357808b0122023c6518021007232cc4b9828880730244018808b014e00e46628023004201c40508cc08073029c045809100620084357832f1966008c0c48c8100e23304089844d196e3b2c01c85d50ad500e60458091011e089c651403180e2008401180a70b5e022c0478031162a070c01c80950b8a273c6c080b506f1025618381c30e8e022c047832f193e08e4047808b0386062463d8ca51bc6158c2268112807301c40108de90656022c053808f195201c46f48ca50042008c0508c9e806301c40108023014e022c5f58de90062171c1958785072608c404a8107031200e2018c0710042008c5f58de90b5e00c45dd80951a72196408185e1074102560388de90042008c053808d0116323464780a1190d00c6038802100462fac6f480a7060e0234045803109522aac0dd8c8d191e06ac64385fd023a025201cc10f017100c60388de90042008c0538de307ca00c4057818914ae02e405680390fe502b6056880c821f044c04580a1197e113464140b9811632d46588c7d089a208441384af103902be0388de90042008c053808d0116323464780a10656321a050c5fd022620d4256882e80e3008401180a7011a022c0478071038e07343578c8517d6300c263407180461322010c023014e01c40b2802109960282010c165060e0084254808d0116) (ReplayFast.packedGroup 6 0x17141ce85df0132004c60385910505002e00582e6814b002c05840a18016080a04cc00b043d025e0058e70812b002c433409380163642048c00b16c9023e0058bb6811b002c2fb407d801616b203cced510c501de250804480070d3c001406980c20b4a028c53900e900ee2398074806f0c4431c401b801601da00cc6a30d4a360c36487430c01002e00c800b02c60232007c3bf00e9002e047801b001616c42d780930a0e01a40078aed171e2dcc7af8a351c9218f401b879d0a922ed201bc00b0b62196c03c807d16ba00dc01d814f160604d4595400f8b5e01a40498507011e006c00585b10be6003c10c8b030c6a00740fa80511ebe025c5c182751ea63a6c72486a10c7a0a7c19a80910f3a025204bc0750b6216bc2a4889a812301e403e803b029e04d416d40518b6216bc00d805080d301a477785f1003607fc5c3805d080a16c44a24069811e006c00585b10b5e003c5d78aed16ba2dcc7ae8bb50f3a01a2007c5af003616c4007805195fe16142a48b06801f16bc047801b0b62003c5c185850a922e22007c0930b5e025c01e8507003616c47aa8e490c7a3a943ce80910a922fd4028800f14762f6204bc507011e006c5728b5916ce144c2c2857f16c62dac28d8b6c8127006c00585b10b5e150429b8bb50b062fd2047c00b0b6217cc04782310126099c4684093801616c42f981fd0125023e04780968123006c2d885af0a923d8a047c091011e006c290852717ea15fc5fe4097811e006c04b851d1ec601d204bc5b10b26163c2d785490a510246005808f176a14840058aed00362ebc5d483b700e9023e005808f15da006c5d783cf00e9023e00d808f0afa16145fb852717be0ef403a408f8036161457f401b811e006a028c00b0b6217cc13788d08037006c2d885af0a922c1c0488075001616c42f985af078e0eec5e9838b07f209bc58d846f029e213200dc0510035024e31a8218803701d47ae801b0b6201ae3568dce80a3017400585b10be608643568b8707220fe405540198b6216bc0e4400b811e16c42d785490016024c1ab8b068017024c2c9858f00163d7474f8b07003e369a005c097012600642d8858f0b5e0e9c2a28be7160e301c48a805100160da47678b5f00d6367a04bc09300ea16c42d780970a8a14dc58380f916f6368c5ec801f07520eb45f340979eba024c2d885af1cc2008c3e28b06804703e4011409381263d74048c0751d96024204ac54917e9024e7ae807501260eec5f3409387a201d2048c3d1078e2f6200dc01b0122097457c4091875e0ef457a408f8b6216bc3e2405180ea17c42d88bf5160e0eac5ec838b1466060c028895e8033006404b802b012638bc154408d8b5e0b62038c31d0af639da013c0d705fe009c038408b81ae0bfc03840899c721202043c09701321562039ca8b00e901ae15082a309860c8202fcdd91d5a273202dc70b148619e202cc3010c49005629e85c71155000e001801480ab352427e8d0a8097283c2b6857300be109a022c95d00ea114c4a7403980c236a2010c0f7004100c61d98074804702946d140219b46007c0108dcf1aa500865ba8d4b00130eb403a400581561952001c0050e4a008c00140058d6e00e4044804b000a200401087d701022052002c04b0e0602340488b9f0062001441580390a8e1adc0044005812202343818b9f0d6e19fc01c8005066a022c40287af16fe2ec43ea80450ea900c6048808d0e062e7c02586b7006200e43d7880516fe0162018c0cd00720224040803080971dd43cc8791012202343818b9f0f421adc33f803901162dfc5d8879501521d2a01cc003000a0cd42334023817e008c001400580060014011c5b90b6e1f1a002c003000a02fa010cb7f0f6100263db8b7f0fb9001639287030d6e008404680910096002430f803900d60154043803100460b845bf800480631adc046808f00621ea415b87aa80ab1c0c02a882d0942202a02ac08d01222d1201cc61f00720c0c04488370f6e2dfc3ee831f0b2a09141bf8f6d033e016a004c7250096000c3918d830d6e022400487cd106e20ec2dc80950fba0914039805506160e34059880880ab18046558054812b023404782e880e71d7c392867f011a022c3db8bb1102901562ae8d0d0f09002602587231b06022402a855d001223bc3d487b9017a1eac04087ae8013012c39286b716fe00240668023004e202a004c7250cfe0234045800903261d82004c72500621a940448081000e002410782af023500c635b8b7f0cfe0234045803080e3091404080c480ab01c402587250d6e0154039407189d61e2202ac7250d6e2dfc33f808d011601c402a8bb10fae2eac40b4073811a023c47787a90f72156c17487aa80e303340118bab101501563b0855b0ea1012e04680030e4a1c0c35b867f0122022c3d287930096031c3c8879b16fe2ec45cf87950e9601543d0404b8e4a1a941078dd90f2100e62f080b680631d445d887d6804703343ea40218f5a1e5c3de800308ce02243fa802101821ae408482f90fd50086001808d011e009c06687d100e6031a001c0030ec900163da8b9f0f61000e0018005011a024404580210f6a1d343d88431032100860118021000600c4409895101ca1c045d14031811a022c5d880310d021f246f68d8480630234048808b01d9008e01080050eba02843ab4021811a))) (q (q (ReplayFast.packedGroup 6 0x2fc08b803306d203e400280e51d9603aa008c15f027200440a98d448067045405f8031822e0086019899f00660134211800501c20084018800f1a8e34cc51c857f01ed01360198c07133e01cc028804c80e725941ff4051806227c4002404d8066267c6a3800f000a365c0268cdb016a3d0a019c033007700ec0608004807704e41d3842301b60fbc1fc80b50076258c02880730a8613ec0258553149101ce6ab8caf1aa606c461c4033822a02fc2f6812100e6146c03c8005006603444d54073822a02fc0a680db15de04e407580050822133406d85ef015e01cc1fc826f02ae01d40b18c3682af058c6a8407380e6108c00240f981f22454603815682c7232c25888ce82bf04e405740f7801e3532060c0e50062366406040e5801e034461840db81b630cc0728d4681b7002403a8c3080b303dc08b80bf133e399c5dc4033800a0344614402b805603440188c3e8057310403a8d62803b00cc015801d00b102d601480da815702ac6b180091ac102ae00780311abd00be017802b003a149412485548153054c055406180c202a203fc061016a01fa009c01300fd056e455807e82b301846d6415780c219ba0aac9cf00fd054e030890a82a30184767414d863601fa0a5c061147d032603080c8829301844ec414780c224220a2c061097d050e03082a4827f018421b413d80c20e7a09dcf2300fd04e64f4807e826f01843fe41358fa601fa099cde900fd04be2ea807e825b0184537412b981201fa094cbd500fd049e0308e628247177403f4121941601fa08fc0610e2d04760308308823736cc03f41198bae01fa08bc62100fd04562e3807e8227018447b411180c2227a087c06114d5043603089ec821701844f0410980c22492083c0610ed9040e03087be8203018448f40fd80c2247207dc06114a903ce030888081e3018444a40ef80c20caa076c06114c903a603089b481cf018453340df80c224a206cc06114d1035e29e807e81a701844f540c780c20a9a061c061124d02fe2ec807e8167018446140b180c22722021c0611219008e0308a28803f0184169400180c200145688000803316fc00c4001803e33ac03a8c0b133e000200fcecb0003001467480e5181636ec0118cd9016233bc67480e51816301c000800919d62904669801f009e333c5a38042804733a40728c0b0012008c67540b18162037c67540b19d96035c67440a3820201fa02cc05901450216030892080af01847c5405591b60c44006c06111b9001603f806100aa171c18d85d90bde00346038005050e01fc02a831b0b8e11c4103896c800b001410c400d80fe01545058c3500ea353c290800d01ca35240618d5b0636141c0588413145e342c02b8e8f195a392431e83ea80ab0e9c6a78075186a301c03f80df00ea30d400489e91a9232b45ba8d591a922dec69a80d3141e150c6ad805509fa0364006823110ea270400888d88077021401d89508163053c0588cdd029233d40aa8dd7186902c60ab8153186a179c67a40af92b6259c057845112e902be4a5898300fe18844bd88f30f1e178446c8f250036224448c803512b5018e0408062802b253406d807f0026256c03f8061123e18844a9801512aa0224464891100362502030c06100fd0126024807e805b0e4c01640ad815a00240728c3e815b30f403a8d5e815730bc03a80e51a82366469f40a9924a240c4bd8d0311d5029e06284f1170215642ae82331385028609280e680ff02ac05880b300fe02a404080a7019a02b40578035014102f6062822880c7244c01ac03500c601da01ac4eb19722e6403186a3018a1ad42ac823304862e940b380bf018e02f401a40b58a7a1fa40188897058e02d203cc079084503060688c32817f02fc06080c681cf10bc22040199bf20c4400c4075877601d2072c3c700e903861e5807481bf0ee403a40d7878a01d2068c3cd00e9032e1cb8074808b126402240c7893a0112062c3e1008903061f18044817f10e402240bd8876011205cc49f008902de1a38876816b177c06840818a62020204fc2ff013d02ce1158978816308ac41c40af8456223a056c22b122d02ae1158948815308ac46b40a7845623c2050c22b12b101fe1158980800b301c48a800480df3764756806e80f73764756898880d713c404380d301ba091c42a406989e2021c06980dd047e215201ec85d00e900e6200838f07f900b624b80448053114c03a4013805a00e40148013008a0dec0ef88bd117e21e4464858b02d500b64f48069005a1374270839d15620fb2016c03d181217142ef8691014e373c04c8a39005a300c19289da807b27a40308af0805300a46f480130b2201aa014c06b007a188434884dd09c203fc309839d1c5a01ec014406b80fe00f4035862100f60e9a03fc07f014e00f402e8c0909fa086c00985c50bbe0282053c28300e901fe01e84b913d100f601e80fd007a032c03082aa807b00f42e28269014e01fc450882480ff004c261807e814f079c01c403d807a17d413384690d2203c406f889d17c900f601e81df007100f623480130b8a0e74261886d0c42029c01e8074814f0bfc19f403d8072301c234839d098627a400985c50bbe026405380f50ff605840f3886d00fe09c401e8a5b015202ac1d98047181502ae05483b3062e309a054c583189d00f61e683bb007a0c5c69840a788d2) (ReplayFast.packedGroup 6 0x11c0db81050ac2000c00b8140800b001400880af001201c44758005002202bc00483110002035c00d4009801a041c0808019024e0004005800901650066059810901fa037c01a808100850046009800f003223a4008801d91121e044a8896d1286018c4b84011802605544a1400f8026038a002c005117d0026079809301f9001646d8005015e23f43b48903120e23ec0aa808110fa00d447a40059206001406688fa800b000406b85f9022624140078089011623d2000c00100420024107802b000a003e06f8071120d001600280090256003c01384eb166e292c4b5820100da239c776802f13822b7c06e801d05f63ccc05e88c6801f0014004812b043209140078d9f013e2b7c3494005804a001401580210012083c00f82f500621a8c00885bf056201c46c180fb021e03b40118abd014d007e016801f004a00ac004820f019a0004008805e806300b4012801f00562804069847713ad00b6012802b004200241078219149638c403d86a30022360c08a84e900da085c0fe84f30aba262c3004025828e008200fc021028e00840158009041e01bc35586f7025603bc0088115003e086401d870f002a0804274812f024a2cbc03e837b0859007e004820f005601bc00880210d4a1b243518d83025603bc00f86010aba15dc2bd8d370672015c68680de803f16242df8015057e034c08880b1021a042c081803480231a8c6c18021195604ac07780110fbe1802008c6a31b06008465586a50d9200242ae85770af634dc19c805701b23b0c096400580560084004820f006604ac0ad81150b66001425380b90022009403786a31b06180c655801e802300b4002801102b6167c08a80090256009c01c402d800a12944a34005802200cc08b802b00420024107812b03be023c0ad85b3022a16740778025022e01bc3518d830c0632ac2558963000a14b4259802c804b056c2cd81370192077c03781430d561bdc0508d290279004600480110092045c0ad8599043204743a288c6802300cc01281df001208640ad81151c1200dc776812b15be3b0c185802b041e00540188dd900220b0a018c5b3022a008409586a31b0600fc30040258012056c08a8e09006e3bb410b8e310056083c010868f004a059c00a803105861aac341818f10f100c6008803100e203ca01dc0f100e2224a01bc04f00ba00f2015c02b11d623bc006801911d200840ad811511c626b409580090b3200dc2ae836f0c0100de59b805d15e6045c7618bc50466019c776824507a60e4c125813501de016c05c80e9113226c42188082803321cc00a4009807600640208a9900420024095803f006e160474c4041803200ec0108009120625dc2c08130803300ec0048ee30042240c475895311a2006409289450296222a01dc1091532037a01bca99120d00ae02a802080130024015401b8a5e23b2004c021008200240848311120500260228041006600dc0ad8599022e04ac01d801b012603bc00a805300123392022c945008300dc08b8128806f00dc01d8041153203344a34041807600dc0a589448077234454c88d4806f00dc0958021120222244a888e9024a36143518d8300c22a6409d80e7034a2b6201bc0150056008401b888d15320d7201bc03708a2021201bc12508a2340c47f402b91de2a644754021825602ba001c1f70005007e2598962801f13e417f8245130a02dc31a4005827e0012005c2ed000900260b08004800300ec06b8945000a00dc01d822d01ae00042d185a5112e002400780a50fc601041aa40018016014400280370026000408a801f01de054c0f3804b0055002e0288001006e00ec08f8149009a005406b811510e623a44898889173204941ea86ab00ee1a0c01081950016031404d817f15de3dcc1da4001806e00ec06b8059023e052402682ff008a005445b8ad501aa271c0004059800a00ec06b82ed00362342028c00500760bb404880930952218c002803b01ae0bb401981cf03b6025c4d48115052e2112024c1df006500de1f6800501fe00ec4f382ed022a00dc28d8133013a0124047804b81de033c04c4049807600dc28d80d71352148408a85c8806f00ec06b80491352001402583f700760bb41168009011a035c019815d0092279c183808f1a12004c07781530a5a00540428037116d012e002803b045a035c1768d0900261294026808f01de012a026c00500760bb4051404b827a02b2004c07f0fc600243f4404981fe342402481d7006501262788087022a1084186806900d62112022c62b048a36d4436403b8092045408c811706b900de47589031b0a004c01b80ae80732f1c5d38245160607141714033803e0012018c125002900861fe8095007100467b288da800b00440028020802300440634005800a13740088033006200ec06588d28077004446540318022232c0028033074e354408b80bf0b3a057c22384b319e613845f68044800b00440028115017e031c0184005800a030401d8c07133e00446db88c6807700440638020805700ac5ba80aa802300cc008803b0042048c02c8542807703e448a8b7b017e046c2cd85030a850046019804d018200141d380db027200ec2a1811709f6012c0288151166a05140ac801b0021014601980c1000a0e9c06d803b046a045c0268543017603d427e813904de0bfc07780a8809b048c01d4033822a)) (q (ReplayFast.packedGroup 2 0x2bc002820f0002042408980d7018600240a3800701bd00262af85bf0202180439b86a51b0a03cc06680fc800700140198003015e083c00489050a5e051c45f8903000e241a004c001000a00cc00180d71205000e057814f056216fc188833b1c7a14bc10e86c90d961b1c03286a50d66360c6fc89dd1ae2) (ReplayFast.packedGroup 1 0x111c600a447240018002004c00a800310e6250a001c0010026003c00a815510e60072000c0030166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24170 : (runProg 6 (evenMask 217) (s24170,get4 s24170 0) p24170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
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
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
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
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h54 h56 h64 h80 h84 h90 h91 h100 h103 h106 h107 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u108 := (R u44 Z2242 44)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s24170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4515 u38 38) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5458 u38 38) u50 50) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u118 118),Z6724,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z189 u100 100),(R (R Z4908 u20 20) u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1146 7),(R (R (R Z5668 u53 53) u100 100) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6911,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3454⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1536 126),Z6012,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2608 u118 118),(R Z7322 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3733⟩,⟨⟨Z646,(R (R (R Z5188 u20 20) u53 53) u84 84),Z646,Z646⟩,⟨(R Z1736 u50 50),Z6428,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u56 (R u54 Z2891 54) 56),(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4595 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R Z5509 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2071,Z6815,Z2071,Z2071⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4965 u91 91),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1210,(R (R Z5720 u38 38) u107 107),Z1210,Z1210⟩,⟨(R u126 Z2382 126),Z6975,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨Z453,(R (R (R Z5118 u20 20) u84 84) u107 107),Z453,Z453⟩,⟨Z1588,Z6084,Z1588,Z1588⟩,⟨Z2649,(R Z7596 u28 28),Z2649,Z2649⟩,Z3854⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1791,Z6488,Z1791,Z1791⟩,(R u121 Z2958 121),(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4749,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,Z5565,Z1054,Z1054⟩,⟨(R (R Z2161 u46 46) u58 58),Z6851,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5059 u20 20) u22 22) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5796 u50 50) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2430,Z7024,Z2430,Z2430⟩,Z3609⟩,⟨⟨Z515,(R (R (R (R Z5138 u20 20) u38 38) u84 84) u106 106),Z515,Z515⟩,⟨(R u80 Z1635 80),Z6208,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7734 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z3983 u22 22)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5380 u90 90) u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1830,(R Z6560 u28 28),Z1830,Z1830⟩,(R u57 Z3033 57),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4842 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5628 u53 53),Z1114,Z1114⟩,⟨(R u44 Z2251 44),Z6888,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3412⟩,⟨⟨Z334,(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),Z334,Z334⟩,⟨(R (R Z1469 u30 30) u61 61),Z5964,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u80 Z2495 80),(R Z7135 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3647⟩,⟨⟨(R u80 Z584 80),(R (R (R (R Z5159 u20 20) u50 50) u84 84) u107 107),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u1 Z1666 1),(R Z6364 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2834 56),Z7771,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4107 u53 53)⟩,⟨⟨(R u80 Z798 80),(R (R Z5432 u38 38) u91 91),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1905,Z6636,Z1905,Z1905⟩,(R u126 (R u121 Z3155 121) 126),(R Z4407 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4531 u38 38) u50 50),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z5472 u91 91) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),Z6741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3246⟩,⟨⟨Z194,(R (R Z4914 u20 20) u84 84),Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R (R Z5676 u53 53) u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2321 u61 61),Z6925,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3491⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1547 u90 90),Z6024,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2619,Z7515,Z2619,Z2619⟩,Z3752⟩,⟨⟨Z651,(R (R Z5208 u22 22) u91 91),Z651,Z651⟩,⟨Z1757,Z6442,Z1757,Z1757⟩,(R u57 Z2941 57),(R (R (R Z4175 u20 20) u53 53) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4623,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5515 u50 50),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6829 u28 28),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3317⟩,⟨⟨Z288,(R (R Z4991 u38 38) u100 100),Z288,Z288⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5734 u38 38) u53 53),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z6981,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3568⟩,⟨⟨Z464,(R (R (R Z5123 u20 20) u53 53) u84 84),Z464,Z464⟩,⟨(R Z1600 u91 91),Z6124,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2660,Z7605,Z2660,Z2660⟩,Z3861⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6506,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u121 Z2962 121),(R (R Z4255 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z5583 u53 53),Z1067,Z1067⟩,⟨(R u44 Z2197 44),Z6860,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3372⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5063 u20 20) u22 22) u84 84) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1361,(R (R Z5806 u50 50) u107 107),Z1361,Z1361⟩,⟨(R (R Z2449 u103 103) u107 107),Z7036,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3615⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R (R Z5146 u20 20) u38 38) u84 84),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1641,Z6232,Z1641,Z1641⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7743 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z5418 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,Z6576,Z1834,Z1834⟩,(R u121 Z3055 121),(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4861 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5638 u50 50),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z2255 44),Z6892,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3422⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1473 u61 61),Z5980,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2535 121),Z7147,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨Z609,(R (R (R Z5168 u20 20) u53 53) u84 84),Z609,Z609⟩,⟨(R u65 Z1689 65),Z6392,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2866,Z7781,Z2866,Z2866⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R u80 Z803 80),(R Z5436 u91 91),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1921 u103 103),Z6648,(R Z1921 u103 103),(R Z1921 u103 103)⟩,(R u126 Z3198 126),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4555 u106 106) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5481 u91 91),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u7 Z1992 7),Z6757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3257⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4920 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5689 u53 53) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,Z6959,Z2334,Z2334⟩,Z3503⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,Z6036,Z1560,Z1560⟩,⟨Z2632,(R Z7578 u28 28),Z2632,Z2632⟩,Z3762⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5226 u22 22) u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1763 u106 106),Z6452,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z2950 121),(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4659 u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z5531 u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2089 57),(R Z6840 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322⟩,⟨⟨Z292,(R Z5022 u107 107),Z292,Z292⟩,⟨(R u57 Z1239 57),(R (R Z5759 u106 106) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,Z7002,Z2407,Z2407⟩,Z3574⟩,⟨⟨(R Z488 u106 106),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1604 u91 91),Z6172,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2664,Z7668,Z2664,Z2664⟩,Z3875⟩,⟨⟨(R u7 Z719 7),(R Z5335 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z6516,Z1822,Z1822⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4779 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R (R Z5589 u100 100) u107 107),Z1074,Z1074⟩,⟨(R u44 Z2243 44),Z6866,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3378⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5067 u20 20) u22 22) u50 50) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1439,Z5831,Z1439,Z1439⟩,⟨Z2454,(R Z7097 u28 28),Z2454,Z2454⟩,Z3620⟩,⟨⟨Z548,(R (R (R Z5150 u20 20) u84 84) u106 106),Z548,Z548⟩,⟨(R u80 Z1646 80),Z6268,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2764,(R Z7751 u28 28),Z2764,Z2764⟩,Z4067⟩,⟨⟨(R u80 Z787 80),(R (R Z5422 u91 91) u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u44 Z1838 44),Z6600,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3102,Z4371⟩⟩,⟨⟨⟨Z141,(R Z4869 u107 107),Z141,Z141⟩,⟨Z1129,(R Z5649 u53 53),Z1129,Z1129⟩,⟨(R u44 Z2259 44),Z6896,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3428⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1487,(R Z5992 u28 28),Z1487,Z1487⟩,⟨(R u121 Z2544 121),(R Z7217 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3690⟩,⟨⟨Z625,(R (R (R Z5174 u20 20) u53 53) u84 84),Z625,Z625⟩,⟨(R u65 Z1698 65),Z6404,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2875 u103 103) u120 120),Z7801,(R (R Z2875 u103 103) u120 120),(R (R Z2875 u103 103) u120 120)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R u80 Z808 80),(R Z5442 u91 91),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1954,Z6672,Z1954,Z1954⟩,(R u126 Z3205 126),Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4582 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5498 u50 50) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6799,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3261⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4947 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5704 u53 53) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2344,Z6968,Z2344,Z2344⟩,Z3519⟩,⟨⟨(R u65 Z431 65),(R (R Z5114 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1578,Z6068,Z1578,Z1578⟩,⟨Z2644,(R Z7591 u28 28),Z2644,Z2644⟩,Z3824⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5247 u22 22) u38 38) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1787,Z6468,Z1787,Z1787⟩,(R u121 Z2954 121),(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4688 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5551 u107 107),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u121 Z2126 121),(R Z6846 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3333⟩,⟨⟨Z296,(R Z5047 u53 53),Z296,Z296⟩,⟨(R u121 Z1279 121),(R (R Z5777 u50 50) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2418,Z7017,Z2418,Z2418⟩,Z3593⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z5133 u20 20) u84 84) u100 100),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6196 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),Z7705,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3885⟩,⟨⟨(R u7 Z725 7),(R (R Z5355 u90 90) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1826 44),(R Z6536 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u57 Z3022 57),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4822 u53 53),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z5608 u106 106) u107 107),Z1107,Z1107⟩,⟨(R u44 Z2247 44),Z6881,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3385⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5072 u20 20) u22 22) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5843 u53 53),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2484 80),Z7123,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3641⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u80 Z1652 80),Z6350,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2770 u118 118),(R Z7761 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u80 Z794 80),(R (R Z5427 u53 53) u91 91),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6622,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R Z3120 u108 108),(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4904 u20 20) u22 22) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5661 u38 38) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2264 44),Z6901,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3445⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1498,Z6002,Z1498,Z1498⟩,⟨(R u121 Z2551 121),Z7258,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3715⟩,⟨⟨Z632,(R (R (R Z5181 u20 20) u50 50) u84 84),Z632,Z632⟩,⟨(R u65 Z1704 65),(R Z6412 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7825,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5450 u53 53) u91 91) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,Z6688,Z1963,Z1963⟩,Z3211,(R (R Z4478 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4519 u38 38) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5460 u38 38) u53 53) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u118 118),Z6731,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5670 u100 100) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6916,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3456⟩,⟨⟨Z387,(R (R (R (R Z5096 u20 20) u50 50) u84 84) u91 91),Z387,Z387⟩,⟨(R u126 Z1541 126),Z6018,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u118 118),Z7370,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3735⟩,⟨⟨Z647,(R (R (R Z5189 u20 20) u53 53) u84 84),Z647,Z647⟩,⟨(R (R Z1737 u38 38) u50 50),Z6430,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,(R u56 (R u54 Z2894 54) 56),(R (R (R Z4168 u20 20) u50 50) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4607 u53 53) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R Z5511 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6818,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4966,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1222,(R (R Z5723 u38 38) u107 107),Z1222,Z1222⟩,⟨(R u126 Z2384 126),Z6976,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3563⟩,⟨⟨Z456,(R (R Z5119 u20 20) u84 84),Z456,Z456⟩,⟨Z1589,Z6092,Z1589,Z1589⟩,⟨Z2651,Z7598,Z2651,Z2651⟩,Z3858⟩,⟨⟨(R u80 Z690 80),(R (R Z5272 u22 22) u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6492,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R u121 Z2959 121),(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5576 u50 50),Z1056,Z1056⟩,⟨(R u44 Z2191 44),Z6853,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3355⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5060 u20 20) u22 22) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5798 u53 53) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2437,Z7025,Z2437,Z2437⟩,Z3610⟩,⟨⟨Z519,(R (R (R Z5141 u20 20) u38 38) u84 84),Z519,Z519⟩,⟨Z1637,Z6212,Z1637,Z1637⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7739 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z742 71),(R (R Z5388 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R Z6562 u28 28),Z1831,Z1831⟩,(R u57 Z3034 57),(R (R Z4331 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4847 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,Z5631,Z1116,Z1116⟩,⟨(R u44 Z2252 44),Z6889,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3413⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5968,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u80 Z2500 80),(R Z7136 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3649⟩,⟨⟨(R u80 Z589 80),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u1 Z1672 1),Z6374,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2851 u53 53),Z7777,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4119⟩,⟨⟨(R u80 Z799 80),(R (R Z5433 u91 91) u106 106),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1914,Z6642,Z1914,Z1914⟩,(R u126 (R u121 Z3156 121) 126),(R Z4408 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4539 u38 38) u53 53),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z5473 u91 91) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),Z6743,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3247⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4915 u20 20) u50 50) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5678 u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2323,Z6926,Z2323,Z2323⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6028,Z1553,Z1553⟩,⟨Z2620,(R Z7526 u28 28),Z2620,Z2620⟩,Z3754⟩,⟨⟨Z652,(R (R (R Z5213 u22 22) u91 91) u107 107),Z652,Z652⟩,⟨(R (R Z1759 u100 100) u106 106),Z6444,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u57 Z2947 57),(R (R (R Z4176 u20 20) u53 53) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4627 u50 50),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5517 u53 53),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6832,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z3318⟩,⟨⟨Z289,(R (R Z5012 u106 106) u107 107),Z289,Z289⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5752 u38 38),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2401,Z6985,Z2401,Z2401⟩,Z3569⟩,⟨⟨Z467,(R (R Z5126 u20 20) u84 84),Z467,Z467⟩,⟨(R Z1601 u91 91),Z6126,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2661,Z7613,Z2661,Z2661⟩,Z3864⟩,⟨⟨Z703,(R (R Z5313 u90 90) u91 91),Z703,Z703⟩,⟨Z1819,Z6508,Z1819,Z1819⟩,(R u121 Z2963 121),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,Z5586,Z1070,Z1070⟩,⟨(R u44 Z2198 44),Z6861,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3373⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z5064 u20 20) u22 22) u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z5817 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2451 u103 103),(R Z7043 u28 28),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3616⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R (R Z5147 u20 20) u38 38) u84 84),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u80 Z1642 80),Z6244,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2757,(R Z7746 u28 28),Z2757,Z2757⟩,(R Z4055 u22 22)⟩,⟨⟨(R u71 Z749 71),(R (R Z5419 u91 91) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1835 44),Z6580,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z3069 u91 91) u107 107),(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4864 u53 53) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5639 u50 50) u53 53),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u44 Z2256 44),Z6893,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3424⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5082 u20 20) u50 50) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1476,Z5984,Z1476,Z1476⟩,⟨(R u121 Z2538 121),Z7153,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩,⟨⟨Z615,(R (R Z5170 u20 20) u84 84),Z615,Z615⟩,⟨(R u65 Z1692 65),Z6394,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2869,Z7796,Z2869,Z2869⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u80 Z804 80),(R (R Z5437 u50 50) u91 91),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1922,Z6652,Z1922,Z1922⟩,(R u126 Z3199 126),(R Z4427 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4559 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z5483 u91 91),Z897,Z897⟩,⟨(R u7 Z1993 7),Z6759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3258⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4922 u22 22) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5691 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u65 Z424 65),(R (R Z5108 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1564,Z6052,Z1564,Z1564⟩,⟨Z2640,(R Z7588 u28 28),Z2640,Z2640⟩,Z3763⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5227 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z6456 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u121 Z2951 121),(R (R Z4195 u22 22) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5532 u38 38) u106 106),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z6841 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3325⟩,⟨⟨Z293,(R Z5027 u107 107),Z293,Z293⟩,⟨(R u57 Z1242 57),(R (R Z5760 u106 106) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2413,Z7003,Z2413,Z2413⟩,Z3575⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1605 u91 91),Z6184,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2665,(R Z7689 u28 28),Z2665,Z2665⟩,Z3880⟩,⟨⟨(R u7 Z720 7),(R (R Z5340 u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1823 44),Z6524,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z3018,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4782 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z5597 u100 100),Z1075,Z1075⟩,⟨(R u44 Z2244 44),Z6867,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3380⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5068 u20 20) u22 22) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5834 u53 53),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2459 44),Z7102,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3632⟩,⟨⟨(R u44 Z550 44),(R (R (R (R Z5151 u20 20) u50 50) u84 84) u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u80 Z1649 80),Z6272,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2766 u118 118),(R Z7752 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z4071⟩,⟨⟨(R u80 Z788 80),(R Z5423 u91 91),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1871,Z6602,Z1871,Z1871⟩,Z3104,(R Z4374 u100 100)⟩⟩,⟨⟨⟨Z156,(R (R Z4872 u53 53) u107 107),Z156,Z156⟩,⟨(R u7 Z1132 7),Z5652,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2260 44),Z6898,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3430⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1495,Z5996,Z1495,Z1495⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨Z628,(R (R Z5176 u20 20) u84 84),Z628,Z628⟩,⟨(R u65 Z1700 65),Z6406,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2876 u103 103) u120 120),Z7810,(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R u80 Z809 80),(R (R (R Z5443 u38 38) u91 91) u100 100),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1955,Z6680,Z1955,Z1955⟩,(R u126 Z3206 126),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4587 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5499 u53 53) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,Z6801,Z2030,Z2030⟩,(R u126 Z3291 126)⟩,⟨⟨Z247,(R Z4950 u90 90),Z247,Z247⟩,⟨Z1177,(R (R Z5712 u38 38) u106 106),Z1177,Z1177⟩,⟨Z2345,Z6969,Z2345,Z2345⟩,Z3521⟩,⟨⟨Z436,(R (R (R Z5115 u20 20) u84 84) u100 100),Z436,Z436⟩,⟨Z1581,Z6074,Z1581,Z1581⟩,⟨Z2645,(R Z7592 u28 28),Z2645,Z2645⟩,Z3829⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5248 u22 22) u100 100) u106 106),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1788,Z6472,Z1788,Z1788⟩,(R u121 Z2955 121),(R (R Z4215 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4691 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u53 53),(R Z5558 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2128 121),(R Z6847 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3335⟩,⟨⟨Z297,(R Z5053 u53 53),Z297,Z297⟩,⟨(R u121 Z1280 121),(R (R Z5790 u50 50) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2423,Z7019,Z2423,Z2423⟩,Z3595⟩,⟨⟨Z493,(R (R (R (R Z5134 u20 20) u53 53) u84 84) u100 100),Z493,Z493⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6200,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2683 56),Z7713,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3886⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5358 u90 90) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u44 Z1827 44),(R Z6544 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u57 Z3029 57),(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5616 u106 106),Z1108,Z1108⟩,⟨(R u44 Z2248 44),Z6884,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3386⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5858 u50 50) u53 53),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2488,(R Z7130 u28 28),Z2488,Z2488⟩,Z3642⟩,⟨⟨(R u80 Z577 80),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1654,Z6356,Z1654,Z1654⟩,⟨Z2771,(R Z7762 u28 28),Z2771,Z2771⟩,Z4091⟩,⟨⟨(R u80 Z795 80),(R Z5429 u91 91),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1897 u53 53),Z6628,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z3121 u108 108),Z4391⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1141 7),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2266 44),Z6905,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3447⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1499,Z6004,Z1499,Z1499⟩,⟨Z2589,Z7262,Z2589,Z2589⟩,Z3716⟩,⟨⟨Z635,(R (R (R Z5182 u20 20) u50 50) u84 84),Z635,Z635⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7830,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R Z4159 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5453 u91 91) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,Z6708,Z1968,Z1968⟩,Z3229,(R Z4486 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4523 u38 38),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1976 u118 118),(R Z6738 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3242⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z5671 u100 100) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6920,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3458⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),Z6020,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2612 u118 118),(R Z7491 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3739⟩,⟨⟨Z649,(R (R Z5192 u20 20) u84 84),Z649,Z649⟩,⟨(R (R Z1738 u38 38) u50 50),Z6432,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u56 Z2897 56),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4614 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R Z5512 u107 107),Z943,Z943⟩,⟨(R (R Z2078 u100 100) u103 103),Z6822,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4978,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1229 u84 84),(R Z5730 u38 38),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2388 126),Z6979,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3564⟩,⟨⟨Z459,(R (R (R Z5121 u20 20) u50 50) u84 84),Z459,Z459⟩,⟨Z1594,Z6100,Z1594,Z1594⟩,⟨Z2656,Z7603,Z2656,Z2656⟩,Z3859⟩,⟨⟨(R u80 Z691 80),(R (R Z5280 u22 22) u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6496 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u121 Z2960 121),(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4754 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5577 u53 53),Z1058,Z1058⟩,⟨(R u44 Z2194 44),Z6856,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3357⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z5061 u20 20) u22 22) u84 84) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1355,(R Z5800 u107 107),Z1355,Z1355⟩,⟨Z2443,Z7026,Z2443,Z2443⟩,Z3613⟩,⟨⟨(R Z540 u91 91),(R (R (R (R Z5142 u20 20) u38 38) u50 50) u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u80 Z1638 80),Z6216,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7740 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z5401 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1832 44),(R Z6568 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u121 Z3045 121),(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4848 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5632 u50 50),Z1119,Z1119⟩,⟨(R u44 Z2253 44),Z6890,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3415⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5974,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2501 u108 108),Z7143,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3651⟩,⟨⟨(R Z596 u108 108),(R (R (R (R Z5161 u20 20) u53 53) u84 84) u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1677 1),Z6380,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2862,Z7779,Z2862,Z2862⟩,(R (R (R Z4123 u20 20) u22 22) u84 84)⟩,⟨⟨(R u80 Z800 80),(R (R Z5434 u91 91) u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1919 u103 103),Z6644,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u126 (R u121 Z3157 121) 126),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4551 u38 38),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5474 u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),Z6745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3254⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4917 u20 20) u53 53) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5679 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2330,Z6929,Z2330,Z2330⟩,Z3500⟩,⟨⟨(R u65 Z418 65),(R (R Z5102 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,Z6030,Z1554,Z1554⟩,⟨Z2623,Z7547,Z2623,Z2623⟩,Z3756⟩,⟨⟨Z657,(R (R Z5214 u22 22) u91 91),Z657,Z657⟩,⟨(R (R Z1760 u100 100) u106 106),Z6448,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4635 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5519,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2083,Z6834,Z2083,Z2083⟩,Z3319⟩,⟨⟨Z290,(R Z5014 u106 106),Z290,Z290⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5754 u106 106) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2402,(R Z6996 u28 28),Z2402,Z2402⟩,Z3570⟩,⟨⟨Z477,(R (R (R (R Z5127 u20 20) u38 38) u84 84) u100 100),Z477,Z477⟩,⟨(R Z1602 u91 91),(R Z6130 u28 28),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2662,Z7616,Z2662,Z2662⟩,Z3866⟩,⟨⟨Z705,(R (R (R Z5318 u90 90) u91 91) u107 107),Z705,Z705⟩,⟨(R u44 Z1820 44),Z6512,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u121 Z2964 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4772 u22 22) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R (R Z5587 u38 38) u100 100),Z1072,Z1072⟩,⟨Z2207,Z6863,Z2207,Z2207⟩,Z3375⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5065 u20 20) u22 22) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R Z5827 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2452 u103 103) u107 107),Z7046,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,Z3618⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1643,Z6248,Z1643,Z1643⟩,⟨Z2758,(R Z7747 u28 28),Z2758,Z2758⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z5420 u38 38) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1836 44),Z6584,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z3071,(R (R Z4347 u50 50) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4866 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5642 u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z2257 44),Z6894,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3425⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1481,Z5986,Z1481,Z1481⟩,⟨(R u121 Z2541 121),Z7155,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩,⟨⟨Z620,(R (R (R Z5172 u20 20) u50 50) u84 84),Z620,Z620⟩,⟨(R u65 Z1694 65),Z6398,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2872 u103 103) u120 120),Z7798,(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u80 Z805 80),(R (R Z5439 u53 53) u91 91),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1923 u103 103),Z6656,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u126 Z3202 126),(R Z4431 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4567 u50 50) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R Z5487 u91 91),Z909,Z909⟩,⟨(R u7 Z1995 7),Z6761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3259⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4924 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5692 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,Z6964,Z2339,Z2339⟩,Z3506⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5111 u20 20) u53 53) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,Z6056,Z1566,Z1566⟩,⟨Z2642,(R Z7589 u28 28),Z2642,Z2642⟩,Z3764⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5231 u22 22) u53 53),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1765,Z6460,Z1765,Z1765⟩,(R u121 Z2952 121),(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),(R Z5534 u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u57 Z2100 57),(R Z6843 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3326⟩,⟨⟨Z294,Z5040,Z294,Z294⟩,⟨(R u57 Z1244 57),(R (R Z5770 u53 53) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2415,Z7006,Z2415,Z2415⟩,Z3589⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z5131 u20 20) u84 84) u100 100),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1606,Z6188,Z1606,Z1606⟩,⟨Z2666,(R Z7692 u28 28),Z2666,Z2666⟩,Z3881⟩,⟨⟨(R u7 Z722 7),(R Z5347 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,Z6526,Z1824,Z1824⟩,(R u57 Z3019 57),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4797 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5602 u38 38) u50 50),Z1103,Z1103⟩,⟨(R u44 Z2245 44),Z6875,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3382⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5069 u20 20) u22 22) u53 53) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5839 u50 50) u53 53),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7108 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u44 Z555 44),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1650,Z6284,Z1650,Z1650⟩,⟨(R Z2767 u118 118),(R Z7753 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R Z4079 u38 38)⟩,⟨⟨(R u80 Z790 80),(R Z5424 u91 91),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R Z1893 u38 38),Z6612,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3115,(R Z4379 u38 38)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4874 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R (R (R Z5653 u38 38) u100 100) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2261 44),Z6899,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3441⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1496,Z5998,Z1496,Z1496⟩,⟨(R u121 Z2548 121),(R Z7252 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨Z629,(R (R Z5177 u20 20) u84 84),Z629,Z629⟩,⟨(R u65 Z1701 65),Z6408,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2877 u103 103),Z7821,(R Z2877 u103 103),(R Z2877 u103 103)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨Z811,(R (R (R Z5444 u91 91) u100 100) u106 106),Z811,Z811⟩,⟨Z1957,Z6682,Z1957,Z1957⟩,(R u126 Z3209 126),(R Z4447 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4591 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5505 u53 53) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u56 Z2047 56),(R Z6808 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z268 u22 22),(R Z4952 u91 91),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1182,(R (R (R Z5713 u38 38) u53 53) u106 106),Z1182,Z1182⟩,⟨Z2346,Z6970,Z2346,Z2346⟩,Z3524⟩,⟨⟨Z440,(R (R (R Z5116 u20 20) u38 38) u84 84),Z440,Z440⟩,⟨Z1582,Z6076,Z1582,Z1582⟩,⟨Z2646,(R Z7594 u28 28),Z2646,Z2646⟩,Z3833⟩,⟨⟨Z686,(R (R (R Z5249 u22 22) u100 100) u107 107),Z686,Z686⟩,⟨Z1789,Z6476,Z1789,Z1789⟩,(R u121 Z2956 121),(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4716 u53 53),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,Z5559,Z1051,Z1051⟩,⟨(R (R Z2131 u106 106) u107 107),Z6848,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3351⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5792 u53 53) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2425,Z7020,Z2425,Z2425⟩,Z3596⟩,⟨⟨Z503,(R (R (R Z5136 u20 20) u84 84) u100 100),Z503,Z503⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6204,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2694,Z7716,Z2694,Z2694⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5361 u90 90) u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1828,(R Z6548 u28 28),Z1828,Z1828⟩,(R u57 Z3030 57),(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4839 u100 100) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R (R Z5621 u53 53) u107 107),Z1110,Z1110⟩,⟨(R u44 Z2249 44),Z6885,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,(R Z5865 u53 53),Z1447,Z1447⟩,⟨(R u80 Z2489 80),(R Z7132 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3644⟩,⟨⟨(R u80 Z578 80),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1659,Z6358,Z1659,Z1659⟩,⟨Z2825,(R Z7768 u28 28),Z2825,Z2825⟩,Z4095⟩,⟨⟨(R u80 Z796 80),(R Z5430 u91 91),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1902,Z6632,Z1902,Z1902⟩,(R Z3123 u108 108),(R Z4399 u50 50)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),(R (R Z5664 u100 100) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,Z6908,Z2295,Z2295⟩,Z3451⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u126 Z1530 126),Z6008,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2602,Z7265,Z2602,Z2602⟩,Z3725⟩,⟨⟨Z641,(R (R (R Z5183 u20 20) u53 53) u84 84),Z641,Z641⟩,⟨(R Z1734 u38 38),Z6420,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u56 Z2885 56),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5454 u38 38) u91 91) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1971 u118 118),Z6710,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3231,(R Z4506 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4527 u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5471 u91 91) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),Z6740,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3245⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1158 71),(R (R Z5673 u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6923,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),Z6022,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,Z7494,Z2613,Z2613⟩,Z3741⟩,⟨⟨Z650,(R (R (R Z5196 u22 22) u90 90) u100 100),Z650,Z650⟩,⟨Z1744,Z6440,Z1744,Z1744⟩,(R (R u56 Z2903 56) u64 64),(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4619 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z5513,Z956,Z956⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6824,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,(R Z3315 u120 120)⟩,⟨⟨Z287,Z4990,Z287,Z287⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5731 u38 38),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2390 126),Z6980,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3566⟩,⟨⟨Z462,(R (R Z5122 u20 20) u84 84),Z462,Z462⟩,⟨Z1595,Z6104,Z1595,Z1595⟩,⟨Z2658,Z7604,Z2658,Z2658⟩,Z3860⟩,⟨⟨(R u80 Z692 80),(R (R Z5283 u22 22) u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6500,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R u121 Z2961 121),(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,Z5580,Z1064,Z1064⟩,⟨(R u44 Z2196 44),Z6858,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3359⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5062 u20 20) u22 22) u38 38) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z5801 u107 107),Z1358,Z1358⟩,⟨(R (R Z2448 u103 103) u107 107),Z7035,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3614⟩,⟨⟨(R Z541 u107 107),(R (R (R (R Z5144 u20 20) u38 38) u53 53) u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u80 Z1640 80),Z6224,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7741 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z4022⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1833 44),Z6572,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u121 Z3046 121),(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4859 u106 106) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5634 u53 53),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z2254 44),(R Z6891 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3420⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5976,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z7145,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3661⟩,⟨⟨Z599,(R (R (R Z5164 u20 20) u84 84) u107 107),Z599,Z599⟩,⟨(R u1 Z1678 1),Z6382,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2864,Z7780,Z2864,Z2864⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R u80 Z802 80),(R Z5435 u91 91),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1920 u103 103),Z6646,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u126 Z3195 126),Z4419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4554 u106 106) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5480 u91 91) u107 107),Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z6754 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3255⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4919 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5686 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,Z6931,Z2332,Z2332⟩,Z3501⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,Z6032,Z1557,Z1557⟩,⟨Z2629,(R Z7568 u28 28),Z2629,Z2629⟩,Z3757⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5224 u22 22) u38 38),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6450,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u121 Z2949 121),(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5520,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2086 57),(R Z6839 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3321⟩,⟨⟨Z291,(R Z5019 u106 106),Z291,Z291⟩,⟨Z1235,(R (R (R Z5757 u53 53) u106 106) u107 107),Z1235,Z1235⟩,⟨Z2404,(R Z6999 u28 28),Z2404,Z2404⟩,Z3572⟩,⟨⟨(R Z487 u90 90),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1603,Z6136,Z1603,Z1603⟩,⟨Z2663,(R Z7650 u28 28),Z2663,Z2663⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R (R Z5328 u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,Z6514,Z1821,Z1821⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4775 u22 22) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1073,(R (R Z5588 u100 100) u106 106),Z1073,Z1073⟩,⟨Z2215,Z6864,Z2215,Z2215⟩,Z3376⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5066 u20 20) u22 22) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R Z5828 u53 53),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2453 u103 103) u107 107),Z7090,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3619⟩,⟨⟨Z546,(R (R (R Z5149 u20 20) u84 84) u106 106),Z546,Z546⟩,⟨(R u80 Z1644 80),Z6260,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2761,(R Z7749 u28 28),Z2761,Z2761⟩,(R Z4063 u91 91)⟩,⟨⟨(R u80 Z785 80),(R (R Z5421 u91 91) u106 106),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1837,Z6592,Z1837,Z1837⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4355 u53 53) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4867 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5643 u53 53),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z2258 44),Z6895,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3427⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z5988,Z1485,Z1485⟩,⟨(R u121 Z2542 121),Z7165,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨Z621,(R (R Z5173 u20 20) u84 84),Z621,Z621⟩,⟨(R u65 Z1695 65),Z6400,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2874 u103 103) u120 120),Z7800,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R u80 Z806 80),(R Z5441 u91 91),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1951,Z6664,Z1951,Z1951⟩,(R u126 Z3203 126),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4575 u53 53) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5492 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3260⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4926 u22 22) u38 38),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5698 u53 53) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2342,Z6965,Z2342,Z2342⟩,Z3517⟩,⟨⟨(R u65 Z430 65),(R (R Z5113 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,Z6060,Z1574,Z1574⟩,⟨Z2643,(R Z7590 u28 28),Z2643,Z2643⟩,Z3823⟩,⟨⟨(R u80 Z679 80),(R Z5234 u22 22),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1773,Z6464,Z1773,Z1773⟩,(R u121 Z2953 121),(R Z4203 u22 22)⟩⟩,⟨⟨⟨Z35,(R (R Z4679 u50 50) u53 53),Z35,Z35⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5550 u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u57 Z2102 57),(R Z6845 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3328⟩,⟨⟨Z295,(R (R Z5043 u50 50) u53 53),Z295,Z295⟩,⟨(R u57 Z1248 57),(R Z5772 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2417,Z7016,Z2417,Z2417⟩,Z3591⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R (R Z5132 u20 20) u50 50) u84 84) u100 100),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z6192,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u56 Z2671 56),Z7703,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5352 u38 38) u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z6532,Z1825,Z1825⟩,(R u57 Z3021 57),(R (R Z4291 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5606 u38 38),Z1105,Z1105⟩,⟨(R u44 Z2246 44),Z6876,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3384⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5071 u20 20) u22 22) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5842 u50 50),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2482,(R Z7118 u28 28),Z2482,Z2482⟩,Z3635⟩,⟨⟨(R u44 Z561 44),(R (R (R (R Z5153 u20 20) u53 53) u84 84) u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u80 Z1651 80),Z6292,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2769 u118 118),(R Z7757 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u80 Z791 80),(R (R Z5425 u50 50) u91 91),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6620,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R Z3118 u108 108),(R Z4383 u106 106)⟩⟩,⟨⟨⟨Z163,(R Z4875 u107 107),Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R Z5658 u38 38) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2262 44),Z6900,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3443⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1497,Z6000,Z1497,Z1497⟩,⟨(R u121 Z2550 121),(R Z7255 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩,⟨⟨Z631,(R (R (R Z5178 u20 20) u50 50) u84 84),Z631,Z631⟩,⟨(R u65 Z1703 65),(R Z6410 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z7824,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5446 u91 91) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,Z6686,Z1961,Z1961⟩,(R u126 (R Z3210 u118 118) 126),(R Z4455 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4594 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z5508 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2052 u38 38),Z6811,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z269 u38 38),(R Z4953 u91 91),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5716 u38 38) u106 106),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u126 Z2377 126),Z6973,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨Z452,(R (R (R Z5117 u20 20) u84 84) u106 106),Z452,Z452⟩,⟨Z1583,Z6080,Z1583,Z1583⟩,⟨Z2647,(R Z7595 u28 28),Z2647,Z2647⟩,Z3835⟩,⟨⟨Z687,(R (R (R Z5259 u22 22) u38 38) u107 107),Z687,Z687⟩,⟨Z1790,Z6484,Z1790,Z1790⟩,(R u121 Z2957 121),(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4719 u53 53),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R Z5562 u53 53),Z1053,Z1053⟩,⟨(R u44 Z2151 44),Z6849,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3352⟩,⟨⟨(R u7 Z303 7),(R (R (R (R Z5058 u20 20) u22 22) u84 84) u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5795 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2427,Z7021,Z2427,Z2427⟩,Z3608⟩,⟨⟨Z514,(R (R (R Z5137 u20 20) u84 84) u100 100),Z514,Z514⟩,⟨Z1633,Z6206,Z1633,Z1633⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7733 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u44 Z1829 44),(R Z6552 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u57 Z3031 57),(R Z4320 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4840 u100 100) u107 107),Z88,Z88⟩,⟨Z1113,(R Z5624 u107 107),Z1113,Z1113⟩,⟨(R u44 Z2250 44),Z6887,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3390⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1461,Z5956,Z1461,Z1461⟩,⟨(R u80 Z2490 80),(R Z7134 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3645⟩,⟨⟨(R u80 Z583 80),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1663 1),Z6360,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2830 56),Z7769,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4099 u50 50)⟩,⟨⟨(R u80 Z797 80),(R (R Z5431 u91 91) u100 100),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1903,Z6634,Z1903,Z1903⟩,(R u126 (R u121 Z3151 121) 126),Z4402⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4907 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5665 u100 100) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z6910,Z2310,Z2310⟩,Z3452⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1535 126),Z6010,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2607 u118 118),Z7273,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3729⟩,⟨⟨Z644,(R (R Z5185 u20 20) u84 84),Z644,Z644⟩,⟨(R (R Z1735 u38 38) u50 50),Z6424,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u56 Z2888 56),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5456 u38 38) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1973 u118 118),Z6713,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z3232 u61 61) u64 64),(R Z4510 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24170 ok24170)
