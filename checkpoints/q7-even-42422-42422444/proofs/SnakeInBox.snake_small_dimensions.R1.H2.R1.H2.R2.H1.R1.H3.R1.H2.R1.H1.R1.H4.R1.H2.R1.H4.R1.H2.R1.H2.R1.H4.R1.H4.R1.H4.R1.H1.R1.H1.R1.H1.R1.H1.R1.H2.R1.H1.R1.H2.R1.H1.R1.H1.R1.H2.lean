import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s16801 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371927859933582409756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 7305658325498614562824) (lf 97318390292645) (lf 97318390292645)) (lf 125909249589412) (lf 9060122648)) (node (node (lf 7526974222789667537028) (lf 123151745466420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1581121) (lf 127552744914956) (lf 1581121) (lf 1581121)) (lf 1144045712428351662) (lf 704523)) (node (node (lf 48930482233365) (lf 136354743648356) (lf 48930482233365) (lf 48930482233365)) (node (lf 128107668906121) (lf 6494001593950499291158) (lf 128107668906121) (lf 128107668906121)) (lf 140204243271902) (lf 774704900767711256)) (node (node (lf 1008911880453079184) (lf 1117012562409242714) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 53332287332425) (lf 828759099599880230) (lf 53332287332425) (lf 53332287332425)) (lf 3424597) (lf 7114227736))) (node (node (node (lf 872488965) (lf 136350985551916) (lf 872488965) (lf 872488965)) (node (lf 4362477613) (lf 108860778528776) (lf 4362477613) (lf 4362477613)) (lf 9076870068535266394278) (lf 85765396856843)) (node (node (lf 7600842271574581133446) (lf 125356808634426) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5033730115) (lf 6051252713483388846100) (lf 5033730115) (lf 5033730115)) (lf 811091) (lf 102260219002891)) (node (node (lf 18143888236557) (lf 1116994970223034426) (lf 18143888236557) (lf 18143888236557)) (node (lf 42336231399437) (lf 8191327228716233981974) (lf 42336231399437) (lf 42336231399437)) (lf 3211535) (lf 1026915279751708696)) (node (node (lf 6778363941) (lf 6124949611188743929864) (lf 6778363941) (lf 6778363941)) (node (lf 12765696389844703002698) (lf 8781695105466144456742) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3440993) (lf 94568469331996))) (node (node (node (lf 73735) (lf 9150611975841031946284) (lf 73735) (lf 73735)) (node (lf 1387172460461703188) (lf 6493929530858903093260) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 136904835916005) (lf 837764092583575563)) (node (node (lf 12013723795) (lf 13422641224) (lf 12013723795) (lf 12013723795)) (node (lf 125907840344261) (lf 7969741118750436147220) (lf 125907840344261) (lf 125907840344261)) (lf 8523817079) (lf 1116998269764829248)) (node (node (lf 4228128799) (lf 9150593972437638709312) (lf 4228128799) (lf 4228128799)) (node (lf 16040845519) (lf 7969786161343779700768) (lf 16040845519) (lf 16040845519)) (lf 3211553) (lf 704536)) (node (node (lf 2617548809) (lf 5903633718300100444168) (lf 2617548809) (lf 2617548809)) (node (lf 123710025195679) (lf 13154844740) (lf 123710025195679) (lf 123710025195679)) (lf 3408241) (lf 10469687324))) (node (node (node (lf 106507) (lf 1116994970222805044) (lf 106507) (lf 106507)) (node (lf 1581243) (lf 7969732107153134878732) (lf 1581243) (lf 1581243)) (lf 893029) (lf 5771788299)) (node (node (lf 85771907383428) (lf 15033172054) (lf 85771907383428) (lf 85771907383428)) (node (lf 48933166964805) (lf 111060607123476) (lf 48933166964805) (lf 48933166964805)) (lf 136904835801273) (lf 139646433132555)) (node (node (lf 53330676293663) (lf 123151745466452) (lf 53330676293663) (lf 53330676293663)) (node (lf 48934106488855) (lf 828755800930730020) (lf 48934106488855) (lf 48934106488855)) (lf 3359035) (lf 109956800512024)) (node (node (lf 6862972516324592599178) (lf 7305631303900850290696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101264032) (lf 127556503011396) (lf 15101264032) (lf 15101264032)) (lf 3416479) (lf 85767679016988)))) (node (node (node (node (lf 1335429) (lf 9372062967922403770396) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 8781397851398063046664) (lf 4228243495) (lf 4228243495)) (lf 61029942616103) (lf 102258473893899)) (node (node (lf 81605370723245044590002182) (lf 1008926169741606964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 175926222913568) (lf 6493929535256949604372) (lf 175926222913568) (lf 175926222913568)) (lf 1657385143260479536) (lf 15033491552)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (node (lf 1044953874296242312) (lf 96767089967126) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1148553160883421374) (lf 918820090991050776)) (node (node (lf 3422871587) (lf 9371981942711529554020) (lf 3422871587) (lf 3422871587)) (node (lf 48933972287513) (lf 8560081975002093977638) (lf 48933972287513) (lf 48933972287513)) (lf 3408215) (lf 126450683002904))) (node (node (node (lf 2483134469) (lf 9150449846254446313516) (lf 2483134469) (lf 2483134469)) (node (lf 106114751766673) (lf 118756383326216) (lf 106114751766673) (lf 106114751766673)) (lf 7047274597) (lf 864776894657298443)) (node (node (lf 10805715085) (lf 12885590080) (lf 10805715085) (lf 10805715085)) (node (lf 14161584323) (lf 7305631310497920057364) (lf 14161584323) (lf 14161584323)) (lf 2023651) (lf 981886979388424203)) (node (node (lf 1279039888305635348) (lf 9372062984415078187066) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13758972100) (lf 828750302701420570) (lf 13758972100) (lf 13758972100)) (lf 3227927) (lf 5637570584)) (node (node (lf 125355869642914) (lf 7969624018563054534664) (lf 125355869642914) (lf 125355869642914)) (node (lf 122610245001371) (lf 8560081977201117233194) (lf 122610245001371) (lf 122610245001371)) (lf 3375461) (lf 10469408796))) (node (node (node (lf 1122439) (lf 13690830900) (lf 1122439) (lf 1122439)) (node (lf 16644571321) (lf 828747003226963980) (lf 16644571321) (lf 16644571321)) (lf 136355080093924) (lf 1008900880973791243)) (node (node (lf 7748434236364146507923) (lf 126457528238156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 918844288368394372) (lf 7010555462912068419604) (lf 918844288368394372) (lf 918844288368394372)) (lf 8523800663) (lf 1008916276754251848)) (node (node (lf 4228112407) (lf 109958277005384) (lf 4228112407) (lf 4228112407)) (node (lf 6107619411) (lf 108862389141536) (lf 6107619411) (lf 6107619411)) (lf 3522857) (lf 15435874328)) (node (node (lf 7046750217) (lf 828744803935240200) (lf 7046750217) (lf 7046750217)) (node (lf 1008928926708908190) (lf 1044943977549987910) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359091) (lf 10469851164))) (node (node (node (lf 1155211) (lf 109956934729780) (lf 1155211) (lf 1155211)) (node (lf 1581213) (lf 828755799320117260) (lf 1581213) (lf 1581213)) (lf 7315693613) (lf 139647037456436)) (node (node (lf 10256777031044682629126) (lf 16643981398) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 48933166964745) (lf 8560262109091584475156) (lf 48933166964745) (lf 48933166964745)) (lf 136904768684216) (lf 136348502523990)) (node (node (lf 53330676293657) (lf 1117012562409111636) (lf 53330676293657) (lf 53330676293657)) (node (lf 103367511432038939215151126) (lf 7305703376888051138596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506491) (lf 109958276907032)) (node (node (lf 837765199679471754) (lf 6125057697579801018376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15504023779) (lf 8191327255104513048646) (lf 15504023779) (lf 15504023779)) (lf 3539325) (lf 1035913683047972892)))) (node (node (node (node (lf 1597575) (lf 981879282806980652) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 7453277314084833198088) (lf 11745452199) (lf 11745452199)) (lf 131407277777123) (lf 9328820248)) (node (node (lf 1433745) (lf 1144037459110920244) (lf 1433745) (lf 1433745)) (node (lf 106115691389089) (lf 8191029990041315360788) (lf 106115691389089) (lf 106115691389089)) (lf 958563) (lf 15435874315)) (node (node (lf 120407060603027) (lf 8043645209526441345082) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829174300739) (lf 999900282413105174) (lf 58829174300739) (lf 58829174300739)) (lf 3293443) (lf 1035913683047514136)) (node (node (lf 15235063971) (lf 101166881873968) (lf 15235063971) (lf 15235063971)) (node (lf 66526963769369) (lf 108862791794726) (lf 66526963769369) (lf 66526963769369)) (lf 3391835) (lf 1117012562409111576))) (node (node (node (lf 10000343173) (lf 981879282807242796) (lf 10000343173) (lf 10000343173)) (node (lf 105564995960976) (lf 8781695088973470040072) (lf 105564995960976) (lf 105564995960976)) (lf 860263) (lf 85770967367708)) (node (node (lf 11879587985) (lf 136352327729216) (lf 11879587985) (lf 11879587985)) (node (lf 15235342531) (lf 6125057704176870785044) (lf 15235342531) (lf 15235342531)) (lf 1859763) (lf 900825487650652224)) (node (node (lf 88521223397525) (lf 105558888316992) (lf 88521223397525) (lf 88521223397525)) (node (lf 5302214727) (lf 93468823470106) (lf 5302214727) (lf 5302214727)) (lf 3195163) (lf 126450682724376)) (node (node (lf 125355869642884) (lf 5903624711100845686792) (lf 125355869642884) (lf 125355869642884)) (node (lf 999919527894007962) (lf 107763951239216) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506533) (lf 981870486713958428))) (node (node (node (lf 1122313) (lf 15033172020) (lf 1122313) (lf 1122313)) (node (lf 16644571321) (lf 7969687071156861091852) (lf 16644571321) (lf 16644571321)) (lf 109412288176133265261609034) (lf 425995)) (node (node (lf 29139004497941) (lf 14630469716) (lf 29139004497941) (lf 29139004497941)) (node (lf 56630687899719) (lf 12349243412) (lf 56630687899719) (lf 56630687899719)) (lf 17114783975) (lf 5772050443)) (node (node (lf 14966595743) (lf 1117002666804428872) (lf 14966595743) (lf 14966595743)) (node (lf 14698569875) (lf 8191327234213792120864) (lf 14698569875) (lf 14698569875)) (lf 3457325) (lf 1008908577555300376)) (node (node (lf 7046832137) (lf 8191029983444245594120) (lf 7046832137) (lf 7046832137)) (node (lf 193520556818520) (lf 14899675230) (lf 193520556818520) (lf 193520556818520)) (lf 3424633) (lf 864776895999770652))) (node (node (node (lf 1155085) (lf 1117004865827602484) (lf 1155085) (lf 1155085)) (node (lf 69823350956091) (lf 828759097855049740) (lf 69823350956091) (lf 69823350956091)) (lf 8523735147) (lf 12483387450)) (node (node (lf 86871553228934) (lf 126458467762266) (lf 86871553228934) (lf 86871553228934)) (node (lf 57729259970569) (lf 87970996813846) (lf 57729259970569) (lf 57729259970569)) (lf 1007675) (lf 1144034161180262490)) (node (node (lf 123705863954589) (lf 1144040757645852756) (lf 123705863954589) (lf 123705863954589)) (node (lf 66526426882133) (lf 882806693040783396) (lf 66526426882133) (lf 66526426882133)) (lf 3506497) (lf 1008918473160097816)) (node (node (lf 24741897609229) (lf 7231862342004387381256) (lf 24741897609229) (lf 24741897609229)) (node (lf 107598678076773038304280644) (lf 127557845188696) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3441023) (lf 981870486714236956)))) (node (node (node (node (lf 1597587) (lf 119858310889516) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 12349145096) (lf 16040452263) (lf 16040452263)) (lf 131407277777063) (lf 126452897726488)) (node (node (lf 1695879) (lf 109963645616186) (lf 1695879) (lf 1695879)) (node (lf 12953460897) (lf 6493947549655459119124) (lf 12953460897) (lf 12953460897)) (lf 974899) (lf 16643981323)) (node (node (lf 8043618172539944263818) (lf 9150503897146556252218) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 927853687049044106) (lf 8560181045397803286550) (lf 927853687049044106) (lf 927853687049044106)) (lf 3211529) (lf 94561490010136)) (node (node (lf 12013887651) (lf 5460866824533992112136) (lf 12013887651) (lf 12013887651)) (node (lf 16644833497) (lf 127554489745446) (lf 16644833497) (lf 16644833497)) (lf 3539291) (lf 1035953265466703896))) (node (node (node (lf 13221601413) (lf 1116987273641639980) (lf 13221601413) (lf 13221601413)) (node (lf 3557187619) (lf 81373255860236) (lf 3557187619) (lf 3557187619)) (lf 8121032805) (lf 1116978477548142603)) (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (node (lf 55531042054213) (lf 7969732111551181389844) (lf 55531042054213) (lf 55531042054213)) (lf 958565) (lf 105558888153099)) (node (node (lf 10537312397) (lf 8412697187890150195264) (lf 10537312397) (lf 10537312397)) (node (lf 14966972619) (lf 6494001599448057430048) (lf 14966972619) (lf 14966972619)) (lf 3375389) (lf 12885426200)) (node (node (lf 126455045701766) (lf 828743704423596040) (lf 126455045701766) (lf 126455045701766)) (node (lf 69825498701911) (lf 118759067680816) (lf 69825498701911) (lf 69825498701911)) (lf 3441003) (lf 1144000075715215388))) (node (node (node (lf 900799099506311300) (lf 16643981364) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11585104751532957909018) (lf 828750301761896460) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 893035) (lf 9060384820)) (node (node (lf 46732801122309) (lf 868436) (lf 46732801122309) (lf 46732801122309)) (node (lf 1035937878814244998) (lf 108861583835156) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1693419988264583256) (lf 7114227723)) (node (node (lf 12819095703) (lf 1035940071327055948) (lf 12819095703) (lf 12819095703)) (node (lf 12544308436063486623764) (lf 91270471270436) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3424565) (lf 1026926274868150296)) (node (node (lf 58827831894059) (lf 6051252706886319079432) (lf 58827831894059) (lf 58827831894059)) (node (lf 123710025179297) (lf 1071975470918910040) (lf 123710025179297) (lf 123710025179297)) (lf 3187075) (lf 900805693153017884))) (node (node (node (lf 80999653353768227677749252) (lf 126450682986548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 140200686117023) (lf 107761535320076) (lf 140200686117023) (lf 140200686117023)) (lf 139654017630414) (lf 1106004)) (node (node (lf 18143619768329) (lf 125359358771296) (lf 18143619768329) (lf 18143619768329)) (node (lf 128107668906183) (lf 6272631657866327261206) (lf 128107668906183) (lf 128107668906183)) (lf 14093884496544902529118) (lf 1144037459110920203)) (node (node (lf 123708011454609) (lf 1035953265466703958) (lf 123708011454609) (lf 123708011454609)) (node (lf 53332287348761) (lf 118758262374436) (lf 53332287348761) (lf 53332287348761)) (lf 3408201) (lf 119852807913496)) (node (node (lf 11068262641749675245580) (lf 8560027915313891016712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128108474179749) (lf 8781695136252470034526) (lf 128108474179749) (lf 128108474179749)) (lf 85770966892568) (lf 8265123215508996046876))))) (node (node (node (node (node (lf 1106053) (lf 9150593952646429409308) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 91268592222216) (lf 97318390243469) (lf 97318390243469)) (lf 127558718357668) (lf 9328558104)) (node (node (lf 7527046280383705464964) (lf 125351037157428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35738356162593) (lf 5903633724897170210836) (lf 35738356162593) (lf 35738356162593)) (lf 7449944113) (lf 1138774)) (node (node (lf 48929945329673) (lf 139653278580836) (lf 48929945329673) (lf 48929945329673)) (node (lf 972888033719779464) (lf 91269531746326) (lf 972888033719779464) (lf 972888033719779464)) (lf 140204243271870) (lf 10469212184)) (node (node (lf 1008911880453062800) (lf 8486529217773582450784) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 66526963769429) (lf 7305703377987562766374) (lf 66526963769429) (lf 66526963769429)) (lf 3473749) (lf 136347495596056))) (node (node (node (lf 2483101701) (lf 837764095804915756) (lf 2483101701) (lf 2483101701)) (node (lf 401453) (lf 7969885227341442498568) (lf 401453) (lf 401453)) (lf 9076843046387410583718) (lf 85771235524636)) (node (node (lf 2214731789) (lf 12483117114) (lf 2214731789) (lf 2214731789)) (node (lf 5033746499) (lf 6125039689778361270292) (lf 5033746499) (lf 5033746499)) (lf 811059) (lf 102263641784378)) (node (node (lf 15944730714125) (lf 9150593969139103825978) (lf 15944730714125) (lf 15944730714125)) (node (lf 1495254455082893380) (lf 8560262110191096102934) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 3260687) (lf 1116987273641295896)) (node (node (lf 6778429477) (lf 6272523563778688778248) (lf 6778429477) (lf 6778429477)) (node (lf 12765696389844703002650) (lf 828759099868315690) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3490145) (lf 7527046286976412385308))) (node (node (node (lf 188423) (lf 1116987273641803820) (lf 188423) (lf 188423)) (node (lf 11363716796102272647188) (lf 6051225687487578062860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 128108608659657) (lf 900814492534374444)) (node (node (lf 14161207443) (lf 136352864600136) (lf 14161207443) (lf 14161207443)) (node (lf 125907571875973) (lf 8560036929110215540756) (lf 125907571875973) (lf 125907571875973)) (lf 8121147495) (lf 1116998268757737483)) (node (node (lf 6375612447) (lf 109956934828104) (lf 6375612447) (lf 6375612447)) (node (lf 1728595) (lf 8560081971703559094304) (lf 1728595) (lf 1728595)) (lf 3244321) (lf 14630469656)) (node (node (lf 7046750245) (lf 6051207670890045292552) (lf 7046750245) (lf 7046750245)) (node (lf 140202833862863) (lf 13289062470) (lf 140202833862863) (lf 140202833862863)) (lf 3441009) (lf 119857237147676))) (node (node (node (lf 221195) (lf 981890277923356724) (lf 221195) (lf 221195)) (node (lf 1532077) (lf 8560027917512914272268) (lf 1532077) (lf 1532077)) (lf 893005) (lf 126452897726516)) (node (node (lf 10470203524) (lf 15301640278) (lf 10470203524) (lf 10470203524)) (node (lf 57729259987013) (lf 118757188632596) (lf 57729259987013) (lf 57729259987013)) (lf 136905708339416) (lf 119855827861590)) (node (node (lf 35736342732825) (lf 7114244180) (lf 35736342732825) (lf 35736342732825)) (node (lf 47834326425623) (lf 7969759141945038684196) (lf 47834326425623) (lf 47834326425623)) (lf 3391803) (lf 109956934729752)) (node (node (lf 783720904639398026) (lf 87970057289736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6913040483) (lf 118760544075846) (lf 6913040483) (lf 6913040483)) (lf 3441021) (lf 981870486714220572)))) (node (node (node (node (lf 1597573) (lf 11543150636) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 6494019600652427411464) (lf 11879702695) (lf 11879702695)) (lf 57731273252903) (lf 105557411430411)) (node (node (lf 1187979) (lf 1117012562409111604) (lf 1187979) (lf 1187979)) (node (lf 12953575609) (lf 828744804740546580) (lf 12953575609) (lf 12953575609)) (lf 202317522370608) (lf 15033171979)) (node (node (lf 50031738724379) (lf 16643981418) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 7969786155846221561878) (lf 1663051) (lf 1663051)) (lf 3195139) (lf 85767678558232)) (node (node (lf 6644097059) (lf 1117018059967381604) (lf 6644097059) (lf 6644097059)) (node (lf 66526426865689) (lf 12349390886) (lf 66526426865689) (lf 66526426865689)) (lf 3424599) (lf 7114244120))) (node (node (node (lf 4630618117) (lf 900814489246040108) (lf 4630618117) (lf 4630618117)) (node (lf 864788446912544912) (lf 127552476479496) (lf 864788446912544912) (lf 864788446912544912)) (lf 7047274597) (lf 85770967351324)) (node (node (lf 11879456909) (lf 12885606464) (lf 11879456909) (lf 11879456909)) (node (lf 15235326147) (lf 87970862596116) (lf 15235326147) (lf 15235326147)) (lf 2023635) (lf 102261695397899)) (node (node (lf 1279039888305635340) (lf 900825484362317888) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 112713499443340) (lf 87971265249306) (lf 112713499443340) (lf 112713499443340)) (lf 3277079) (lf 5771788312)) (node (node (lf 1026915284114751620) (lf 8559919828922833928200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 122060489244874) (lf 12349423658) (lf 122060489244874) (lf 122060489244874)) (lf 3391845) (lf 864776894657495068))) (node (node (node (lf 1237127) (lf 688180) (lf 1237127) (lf 1237127)) (node (lf 16644571321) (lf 7305604284502109274124) (lf 16644571321) (lf 16644571321)) (lf 128108541542600) (lf 1116987273641295879)) (node (node (lf 1220629) (lf 13691076684) (lf 1220629) (lf 1220629)) (node (lf 1026930679425286276) (lf 7969786154746709934100) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7986798679) (lf 1035937874518523976)) (node (node (lf 10805829787) (lf 1117002666804412488) (lf 10805829787) (lf 10805829787)) (node (lf 6107586627) (lf 7969885240535582031904) (lf 6107586627) (lf 6107586627)) (lf 3309867) (lf 868376)) (node (node (lf 3288637449) (lf 7305586267904576503816) (lf 3288637449) (lf 3288637449)) (node (lf 1144037465621381278) (lf 1071965575314260038) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3252619) (lf 136349911810076))) (node (node (node (lf 1269899) (lf 1035937872303685684) (lf 1269899) (lf 1269899)) (node (lf 1417373) (lf 7453250294686092181516) (lf 1417373) (lf 1417373)) (lf 7315497005) (lf 139646432870411)) (node (node (lf 86871553228934) (lf 17046683734) (lf 86871553228934) (lf 86871553228934)) (node (lf 57729259986953) (lf 6125039690877872898070) (lf 57729259986953) (lf 57729259986953)) (lf 1040507) (lf 139647037456470)) (node (node (lf 53330676293649) (lf 1117015860944044116) (lf 53330676293649) (lf 53330676293649)) (node (lf 1777753) (lf 7453277329477995986980) (lf 1777753) (lf 1777753)) (lf 3522875) (lf 1117002666804314136)) (node (node (lf 1417261) (lf 6272631650169745866760) (lf 1417261) (lf 1417261)) (node (lf 15369789635) (lf 8560289158177139441734) (lf 15369789635) (lf 15369789635)) (lf 3359103) (lf 85769021194268)))) (node (node (node (node (lf 1335435) (lf 1116987273641361452) (lf 1335435) (lf 1335435)) (node (lf 12819226795) (lf 7969786148149640167432) (lf 12819226795) (lf 12819226795)) (lf 128108608643239) (lf 9060401176)) (node (node (lf 1695889) (lf 1117018059967332404) (lf 1695889) (lf 1695889)) (node (lf 106115691323553) (lf 8559964871516177481748) (lf 106115691323553) (lf 106115691323553)) (lf 958547) (lf 1106026)) (node (node (lf 120409073885339) (lf 9150449853951027707962) (lf 120409073885339) (lf 120409073885339)) (node (lf 58829979639883) (lf 107762206408726) (lf 58829979639883) (lf 58829979639883)) (lf 3482023) (lf 85769020735512)) (node (node (lf 11476983971) (lf 101166881923120) (lf 11476983971) (lf 11476983971)) (node (lf 66526426767385) (lf 8191246172719034187814) (lf 66526426767385) (lf 66526426767385)) (lf 3440987) (lf 1026943867054456856))) (node (node (node (lf 11074084997) (lf 1116987273641623596) (lf 11074084997) (lf 11074084997)) (node (lf 105564995944592) (lf 6051198665889813790732) (lf 105564995944592) (lf 105564995944592)) (lf 8121032805) (lf 1008892084880637963)) (node (node (lf 792721505079361672) (lf 112163608428616) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1613893) (lf 6493992585651732906004) (lf 1613893) (lf 1613893)) (lf 1728691) (lf 105562176651328)) (node (node (lf 10805813403) (lf 981890277923520576) (lf 10805813403) (lf 10805813403)) (node (lf 7449731143) (lf 12349292570) (lf 7449731143) (lf 7449731143)) (lf 3244315) (lf 136347495333912)) (node (node (lf 10847144907794593103878) (lf 6051198663690790535176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1826911) (lf 108863462883376) (lf 1826911) (lf 1826911)) (lf 3539301) (lf 1026906483658752028))) (node (node (node (lf 4899151881) (lf 15301640244) (lf 4899151881) (lf 4899151881)) (node (lf 1531963) (lf 8781343810401557757964) (lf 1531963) (lf 1531963)) (lf 109412288176133265261609002) (lf 1138740)) (node (node (lf 46731190542357) (lf 15033172052) (lf 46731190542357) (lf 46731190542357)) (node (lf 98530627489893313900199942) (lf 972878684514615316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2039929) (lf 123154362794068)) (node (node (lf 10671579287) (lf 9150566955237920948296) (lf 10671579287) (lf 10671579287)) (node (lf 119860928987282) (lf 6494001601647080685604) (lf 119860928987282) (lf 119860928987282)) (lf 3522861) (lf 900825483422728216)) (node (node (lf 1333122667527831560) (lf 8559964864919107715080) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1585320401457315872) (lf 15570763880) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3449251) (lf 8043645193033766928412))) (node (node (node (lf 42333143965709) (lf 5772050484) (lf 42333143965709) (lf 42333143965709)) (node (lf 69823350956079) (lf 7969786150348663422988) (lf 69823350956079) (lf 69823350956079)) (lf 8523735143) (lf 12886007872)) (node (node (lf 18143619768341) (lf 14630600794) (lf 18143619768341) (lf 18143619768341)) (node (lf 57730333745161) (lf 7969714098252183502870) (lf 57730333745161) (lf 57730333745161)) (lf 1007725) (lf 1117015861950873696)) (node (node (lf 123708011454623) (lf 139646433312852) (lf 123708011454623) (lf 123708011454623)) (node (lf 48934106603545) (lf 12349374500) (lf 48934106603545) (lf 48934106603545)) (lf 3522881) (lf 1026932871938015256)) (node (node (lf 26941055082509) (lf 7453223270889304653832) (lf 26941055082509) (lf 26941055082509)) (node (lf 107598678076773038304280612) (lf 130856380121176) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473791) (lf 1008892084881113116)))) (node (node (node (node (lf 1597603) (lf 125355869110316) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 972878683709308936) (lf 16040583343) (lf 16040583343)) (lf 128108608413863) (lf 136348502523928)) (node (node (lf 1433759) (lf 12482953274) (lf 1433759) (lf 1433759)) (node (lf 106115288670369) (lf 828747003763834900) (lf 106115288670369) (lf 106115288670369)) (lf 1007715) (lf 17046757502)) (node (node (lf 8043618172539877081226) (lf 981886979388637242) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 981897982156300426) (lf 118757322850326) (lf 981897982156300426) (lf 981897982156300426)) (lf 3178765) (lf 864785690750451736)) (node (node (lf 15235113123) (lf 5682227753418909384712) (lf 15235113123) (lf 15235113123)) (node (lf 16644776136) (lf 8191327237512327004198) (lf 16644776136) (lf 16644776136)) (lf 3211615) (lf 1144039658134208536))) (node (node (node (lf 11074183301) (lf 9150593961442522431532) (lf 11074183301) (lf 11074183301)) (node (lf 3557187603) (lf 7969660049559096819724) (lf 3557187603) (lf 3557187603)) (lf 7047258185) (lf 1144000075715018763)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 8560027921910960783380) (lf 55531042086981) (lf 55531042086981)) (lf 958549) (lf 1008911878707740736)) (node (node (lf 720662262378037388) (lf 8486484164185122619456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16040714443) (lf 7305658338692754096160) (lf 16040714443) (lf 16040714443)) (lf 3440925) (lf 13422362648)) (node (node (lf 126455515504774) (lf 81372987424776) (lf 126455515504774) (lf 126455515504774)) (node (lf 69825364451415) (lf 127555160834096) (lf 69825364451415) (lf 69825364451415)) (lf 3457387) (lf 102265050841116))) (node (node (node (lf 900799099506311300) (lf 17046683700) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11585104751532957843482) (lf 87970325725196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7315742821) (lf 5637570571)) (node (node (lf 85771907383428) (lf 16643981396) (lf 85771907383428) (lf 85771907383428)) (node (lf 1035941177416278150) (lf 7969885233938512265236) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1693419988130267224) (lf 136348502523988)) (node (node (lf 14966579351) (lf 8412724216084984234060) (lf 14966579351) (lf 14966579351)) (node (lf 12544308434414017740820) (lf 7969741127546529169444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3473717) (lf 1116998268757737496)) (node (node (lf 58827831861283) (lf 6125039683181291503624) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101313240) (lf 1071984267011932264) (lf 15101313240) (lf 15101313240)) (lf 3219847) (lf 918820091528314908))) (node (node (node (lf 81000833945388945089052676) (lf 136347495596084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864796144299262110) (lf 108861046964236) (lf 864796144299262110) (lf 864796144299262110)) (lf 139654017630382) (lf 688139)) (node (node (lf 48930482233367) (lf 126458870415456) (lf 48930482233367) (lf 48930482233367)) (node (lf 128107668906181) (lf 6493992586751244533782) (lf 128107668906181) (lf 128107668906181)) (lf 14093884496544902529086) (lf 136347495776267)) (node (node (lf 864779649745649808) (lf 139646433312854) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 66526426882121) (lf 127554355527716) (lf 66526426882121) (lf 66526426882121)) (lf 3457357) (lf 123151745450008)) (node (node (lf 11068532859376786292772) (lf 8781388844198808289288) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 127558718603460) (lf 85763786211339) (lf 8412697168098940895260))))) (node (node (node (node (node (lf 1138821) (lf 9371954881531346681884) (lf 1138821) (lf 1138821)) (node (lf 11611185293) (lf 7969741112153366380552) (lf 11611185293) (lf 11611185293)) (lf 1892455) (lf 1105944)) (node (node (lf 7527046286980976582794) (lf 136347495612468) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 175926223028272) (lf 6051207677487115059220) (lf 175926223028272) (lf 175926223028272)) (lf 7315726385) (lf 14630838362)) (node (node (lf 48930482233353) (lf 15435907174) (lf 48930482233353) (lf 48930482233353)) (node (lf 1044945627757707400) (lf 7969741119849947774998) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140204243140798) (lf 864776894657298456)) (node (node (lf 2885984291) (lf 9150621011627589025888) (lf 2885984291) (lf 2885984291)) (node (lf 53332287332377) (lf 96768163708966) (lf 53332287332377) (lf 53332287332377)) (lf 3490133) (lf 139646433132568))) (node (node (node (lf 4630585349) (lf 8043645201829859950636) (lf 4630585349) (lf 4630585349)) (node (lf 4362477613) (lf 8191246156226359771144) (lf 4362477613) (lf 4362477613)) (lf 9076870068535266164902) (lf 10470088732)) (node (node (lf 2214731785) (lf 136351925076026) (lf 2214731785) (lf 2214731785)) (node (lf 13356277955) (lf 6493974571253223391252) (lf 13356277955) (lf 13356277955)) (lf 679987) (lf 102260353220619)) (node (node (lf 18143888187405) (lf 8486529196882861523002) (lf 18143888187405) (lf 18143888187405)) (node (lf 1495254455082893324) (lf 6051252716781923729434) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 3162391) (lf 426008)) (node (node (lf 29140078338053) (lf 6493884492663606050824) (lf 29140078338053) (lf 29140078338053)) (node (lf 12765696389844702937114) (lf 7453277332776530870314) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3514795) (lf 774704903452196892))) (node (node (node (lf 319495) (lf 9372062976718496792620) (lf 319495) (lf 319495)) (node (lf 1387172460461588500) (lf 6125012663782550487052) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 136904835915977) (lf 94563637493771)) (node (node (lf 12013756563) (lf 139651399532616) (lf 12013756563) (lf 12013756563)) (node (lf 125907840311429) (lf 6494019607249497178132) (lf 125907840311429) (lf 125907840311429)) (lf 8121147479) (lf 1144019866924613643)) (node (node (lf 2080595991) (lf 1008916274136907848) (lf 2080595991) (lf 2080595991)) (node (lf 5839167571) (lf 12349341728) (lf 5839167571) (lf 5839167571)) (lf 3260711) (lf 15033171992)) (node (node (lf 3288653833) (lf 6124994647185017716744) (lf 3288653833) (lf 3288653833)) (node (lf 140202833862815) (lf 972886383511928902) (lf 140202833862815) (lf 140202833862815)) (lf 3457393) (lf 123155772080156))) (node (node (node (lf 352267) (lf 1116998268757737524) (lf 352267) (lf 352267)) (node (lf 1532061) (lf 6494001588452941152268) (lf 1532061) (lf 1532061)) (lf 892973) (lf 136348502523956)) (node (node (lf 10256524826167014998022) (lf 15435874390) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 40136939708425) (lf 127553281785876) (lf 40136939708425) (lf 40136939708425)) (lf 136905708339384) (lf 123154362794070)) (node (node (lf 53328528777241) (lf 136347495612500) (lf 53328528777241) (lf 53328528777241)) (node (lf 52232641372183) (lf 8560054952304818077732) (lf 52232641372183) (lf 52232641372183)) (lf 3440955) (lf 1008916274136809496)) (node (node (lf 837765199746654346) (lf 7969714090555602108424) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7181475939) (lf 122059079008326) (lf 7181475939) (lf 7181475939)) (lf 3473789) (lf 1008892084881096732)))) (node (node (node (node (lf 1204359) (lf 94563637559340) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 828759097586614280) (lf 12819243183) (lf 12819243183)) (lf 61029808136231) (lf 109960223064088)) (node (node (lf 1187975) (lf 1144034160575987764) (lf 1187975) (lf 1187975)) (node (lf 12953575585) (lf 82473304375316) (lf 12953575585) (lf 12953575585)) (lf 202317388120112) (lf 15301927012)) (node (node (lf 85232590831888008332066826) (lf 17046683754) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 58829174317131) (lf 12349259798) (lf 58829174317131) (lf 58829174317131)) (lf 3227907) (lf 981870486713761816)) (node (node (lf 11208532131) (lf 9933119508) (lf 11208532131) (lf 11208532131)) (node (lf 66526963769417) (lf 1071957877524906022) (lf 66526963769417) (lf 66526963769417)) (lf 3490135) (lf 136347495612440))) (node (node (node (lf 4630814725) (lf 918828889097732140) (lf 4630814725) (lf 4630814725)) (node (lf 105564995961004) (lf 8191327221019652587528) (lf 105564995961004) (lf 105564995961004)) (lf 8121032807) (lf 85767544340491)) (node (node (lf 10805715081) (lf 119859653066816) (lf 10805715081) (lf 10805715081)) (node (lf 13624729795) (lf 7969714097152671875092) (lf 13624729795) (lf 13624729795)) (lf 2023603) (lf 1116994970222804999)) (node (node (lf 1279038238836817932) (lf 8412616123096857378880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758972044) (lf 7969714100451206758426) (lf 13758972044) (lf 13758972044)) (lf 3408153) (lf 119852807651352)) (node (node (lf 125355399856260) (lf 5534689829625983565832) (lf 125355399856260) (lf 125355399856260)) (node (lf 122060489244826) (lf 891813893100847152) (lf 122060489244826) (lf 122060489244826)) (lf 3424613) (lf 900805692213329948))) (node (node (node (lf 1368199) (lf 704564) (lf 1368199) (lf 1368199)) (node (lf 2031801) (lf 7453178237092054122508) (lf 2031801) (lf 2031801)) (lf 136355080093896) (lf 1144008871808172043)) (node (node (lf 29139004465171) (lf 136353133035596) (lf 29139004465171) (lf 29139004465171)) (node (lf 1026932878448541828) (lf 8560081965106489327636) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114800375) (lf 1117004865827602439)) (node (node (lf 10805829783) (lf 1008916274136924232) (lf 10805829783) (lf 10805829783)) (node (lf 6107586579) (lf 118757993938976) (lf 6107586579) (lf 6107586579)) (lf 3375405) (lf 16643981336)) (node (node (lf 7046832165) (lf 82472499068936) (lf 7046832165) (lf 7046832165)) (node (lf 1144036915530023070) (lf 13557497930) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375481) (lf 9150422815860589019164))) (node (node (node (lf 1400971) (lf 112155823800372) (lf 1400971) (lf 1400971)) (node (lf 1564735) (lf 7969759128750899150860) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 12483354682)) (node (node (lf 10134634630) (lf 123159932829786) (lf 10134634630) (lf 10134634630)) (node (lf 57730333745221) (lf 6493974572352735019030) (lf 57730333745221) (lf 57730333745221)) (lf 1007723) (lf 139646433148939)) (node (node (lf 87045020344130017658339344) (lf 1035953265466703956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 53332287348821) (lf 7969786163542802956324) (lf 53332287348821) (lf 53332287348821)) (lf 3408193) (lf 112155823800344)) (node (node (lf 26941055131685) (lf 6493992579054663139336) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369789603) (lf 8781650087062056714310) (lf 15369789603) (lf 15369789603)) (lf 3383707) (lf 1116978477548601372)))) (node (node (node (node (lf 1597579) (lf 109962706092076) (lf 1597579) (lf 1597579)) (node (lf 16040452267) (lf 8560081958509419560968) (lf 16040452267) (lf 16040452267)) (lf 135805726957799) (lf 123154362794008)) (node (node (lf 1302663) (lf 136347495776308) (lf 1302663) (lf 1302663)) (node (lf 12953526449) (lf 6051225691885624573972) (lf 12953526449) (lf 12953526449)) (lf 974947) (lf 1138794)) (node (node (lf 6862900449933387776138) (lf 8412616119798322495546) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 113813212455107) (lf 108861718052886) (lf 113813212455107) (lf 113813212455107)) (lf 3514795) (lf 1116978477548142616)) (node (node (lf 12013854883) (lf 1507445) (lf 12013854883) (lf 12013854883)) (node (lf 136904298930377) (lf 8560181054193896308774) (lf 136904298930377) (lf 136904298930377)) (lf 3473755) (lf 1035951066443415576))) (node (node (node (lf 13221568645) (lf 1026915279752052780) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 6124985642184786214924) (lf 1466419) (lf 1466419)) (lf 7047258185) (lf 85769020735499)) (node (node (lf 1543675923) (lf 13422461000) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 828752501322055700) (lf 46734412161093) (lf 46734412161093)) (lf 135255098540210) (lf 105558753935371)) (node (node (lf 10537361549) (lf 1116998268757901376) (lf 10537361549) (lf 10537361549)) (node (lf 7449862223) (lf 6125057710773940551712) (lf 7449862223) (lf 7449862223)) (lf 3277083) (lf 139646432870424)) (node (node (lf 95668720124038) (lf 6124985639985762959368) (lf 95668720124038) (lf 95668720124038)) (node (lf 53332690034775) (lf 7969885249331675054128) (lf 53332690034775) (lf 53332690034775)) (lf 3424615) (lf 1035913683047710748))) (node (node (node (lf 79791760533807327459983364) (lf 15435874356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638576050203) (lf 6051252709085342334988) (lf 34638576050203) (lf 34638576050203)) (lf 109412288176133265261412394) (lf 102258474123275)) (node (node (lf 46732801155093) (lf 15301640276) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821735768226848774) (lf 107762072190996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13872496543863466164312) (lf 125353386082388)) (node (node (lf 12819095707) (lf 9150593976835685220424) (lf 12819095707) (lf 12819095707)) (node (lf 48933972254741) (lf 828753601907441700) (lf 48933972254741) (lf 48933972254741)) (lf 3375413) (lf 105558753935384)) (node (node (lf 1400875) (lf 5903651732698609958920) (lf 1400875) (lf 1400875)) (node (lf 193520556818464) (lf 15973417070) (lf 193520556818464) (lf 193520556818464)) (lf 3506553) (lf 9150449837458353291292))) (node (node (node (lf 42333143932933) (lf 119852807913524) (lf 42333143932933) (lf 42333143932933)) (node (lf 140200686117051) (lf 8560081960708442816524) (lf 140200686117051) (lf 140200686117051)) (lf 140203773452495) (lf 12885426187)) (node (node (lf 13745439023113) (lf 136354072559706) (lf 13745439023113) (lf 13745439023113)) (node (lf 12101532535098123534404) (lf 8560009908611962896406) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 208915397509228) (lf 1117015860944044043)) (node (node (lf 123705863938193) (lf 1144050653250650196) (lf 123705863938193) (lf 123705863938193)) (node (lf 53332287348809) (lf 107763145932836) (lf 53332287348809) (lf 53332287348809)) (lf 3547567) (lf 1035940071326973976)) (node (node (lf 59926672416781) (lf 90169080578056) (lf 59926672416781) (lf 59926672416781)) (node (lf 107598678076773038304034852) (lf 127558247841886) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506559) (lf 1035913683047989276)))) (node (node (node (node (lf 7158066364012550996100) (lf 126455380754476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1071957875511640072) (lf 1450033) (lf 1450033)) (lf 131407143297191) (lf 139647037456408)) (node (node (lf 1695903) (lf 119859250413626) (lf 1695903) (lf 1695903)) (node (lf 869299194036617376) (lf 84672327663636) (lf 869299194036617376) (lf 869299194036617376)) (lf 1007699) (lf 864793387331960843)) (node (node (lf 1286173) (lf 1116994970223018042) (lf 1286173) (lf 1286173)) (node (lf 981897982089117834) (lf 122055857782806) (lf 981897982089117834) (lf 981897982089117834)) (lf 3195149) (lf 94563637493784)) (node (node (lf 1351717) (lf 5903588682303826657288) (lf 1351717) (lf 1351717)) (node (lf 1794139) (lf 8560289140584953397286) (lf 1794139) (lf 1794139)) (lf 3318163) (lf 1144040757645852696))) (node (node (node (lf 13221666949) (lf 8486529189186280128556) (lf 13221666949) (lf 13221666949)) (node (lf 102266595197074) (lf 6051207673089068548108) (lf 102266595197074) (lf 102266595197074)) (lf 991337) (lf 94561490010123)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (node (lf 125907571876035) (lf 6494001592850987663380) (lf 125907571876035) (lf 125907571876035)) (lf 958517) (lf 1008911876090232843)) (node (node (lf 2214846491) (lf 981890278997311552) (lf 2214846491) (lf 2214846491)) (node (lf 14966972615) (lf 8560036935707285307424) (lf 14966972615) (lf 14966972615)) (lf 3490077) (lf 13690830872)) (node (node (lf 1035923583015338118) (lf 7969660047360073564168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 105785658223678075989245982) (lf 8191327243009885143088) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3539307) (lf 109961632350236))) (node (node (node (lf 109960357789828) (lf 900822184887795764) (lf 109960357789828) (lf 109960357789828)) (node (lf 11585104749883086422042) (lf 7969714092754625363980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7315742797) (lf 9328820276)) (node (node (lf 10470203538) (lf 17046683732) (lf 10470203538) (lf 10470203538)) (node (lf 1035941177349128326) (lf 8191246162823429537812) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136905775456441) (lf 136347495596043)) (node (node (lf 14966841503) (lf 8486511192379956658252) (lf 14966841503) (lf 14966841503)) (node (lf 12544308436063486509076) (lf 8560036937906308562980) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3506485) (lf 1144019866924613656)) (node (node (lf 90067113590792198824411146) (lf 6493974564656153624584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101313184) (lf 108864805060676) (lf 15101313184) (lf 15101313184)) (lf 3375485) (lf 8043699236229295472668))) (node (node (node (lf 112710479126669) (lf 139646433132596) (lf 112710479126669) (lf 112710479126669)) (node (lf 1144019871287689390) (lf 8560181039900245147660) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 131407076245678) (lf 1138772)) (node (node (lf 48929945346057) (lf 126459138850916) (lf 48929945346057) (lf 48929945346057)) (node (lf 119310502109321) (lf 90170020102166) (lf 119310502109321) (lf 119310502109321)) (lf 14093884496544902398014) (lf 1144050653854679160)) (node (node (lf 1008894837821505680) (lf 1144050653250650198) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48934106505241) (lf 8191327236412815376420) (lf 48934106505241) (lf 48934106505241)) (lf 3490125) (lf 125351037141016)) (node (node (lf 11068532859376786292748) (lf 6494001586253917896712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 127558718603428) (lf 85771235328024) (lf 8486484144393913319452))))) (node (node (node (node (node (lf 1204357) (lf 1116978477548781596) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 8560036922513145774088) (lf 792728653582860428) (lf 792728653582860428)) (lf 61029942616135) (lf 1138712)) (node (node (lf 7527046286980775231620) (lf 139646433148980) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 175926223028256) (lf 6124994653782087483412) (lf 175926223028256) (lf 175926223028256)) (lf 202317522370664) (lf 14630469643)) (node (node (lf 10330573015638421438472) (lf 136354877866086) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1044953874296258696) (lf 6494019608349008805910) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 140203706269886) (lf 900805692213133336)) (node (node (lf 2886000675) (lf 1117015860944126048) (lf 2886000675) (lf 2886000675)) (node (lf 66526426865737) (lf 7969786164642314584102) (lf 66526426865737) (lf 66526426865737)) (lf 3539285) (lf 123151745466392))) (node (node (node (lf 1409392645) (lf 8412580083304722071596) (lf 1409392645) (lf 1409392645)) (node (lf 532529) (lf 8560181037701221892104) (lf 532529) (lf 532529)) (lf 1908841) (lf 10469212171)) (node (node (lf 9731940489) (lf 109964048269376) (lf 9731940489) (lf 9731940489)) (node (lf 13624713411) (lf 828750302298767380) (lf 13624713411) (lf 13624713411)) (lf 111830139851395718072385586) (lf 981886982408585274)) (node (node (lf 10477894764999764770828) (lf 9371972912422530613306) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1495254455082844172) (lf 6125039693076896153626) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 3211543) (lf 109955995041816)) (node (node (lf 94569074278532) (lf 76974940848136) (lf 94569074278532) (lf 94569074278532)) (node (lf 12765696388194831515674) (lf 7969786166841337839658) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3539297) (lf 9150359765465805717532))) (node (node (node (lf 581639) (lf 13422362676) (lf 581639) (lf 581639)) (node (lf 1573049) (lf 6272586616372495335436) (lf 1573049) (lf 1573049)) (lf 136904835899593) (lf 94563771711499)) (node (node (lf 14161240211) (lf 13690896460) (lf 14161240211) (lf 14161240211)) (node (lf 1026932878649893058) (lf 93468420816916) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8523800679) (lf 109960223178824)) (node (node (lf 6375596059) (lf 1026930672914825288) (lf 6375596059) (lf 6375596059)) (node (lf 6107603027) (lf 104464342564896) (lf 6107603027) (lf 6107603027)) (lf 3408169) (lf 15301640216)) (node (node (lf 7046832167) (lf 6493929528659879837704) (lf 7046832167) (lf 7046832167)) (node (lf 140202699612367) (lf 999907981276201030) (lf 140202699612367) (lf 140202699612367)) (lf 3482023) (lf 126454307012636))) (node (node (node (lf 614411) (lf 109956800512052) (lf 614411) (lf 614411)) (node (lf 1581229) (lf 8560036924712169029644) (lf 1581229) (lf 1581229)) (lf 7315693645) (lf 136347495333899)) (node (node (lf 84023517438318590189256710) (lf 868438) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 57730333745223) (lf 8191327227616722354196) (lf 57730333745223) (lf 57730333745223)) (lf 136905708208312) (lf 125353386082390)) (node (node (lf 53330676293661) (lf 1026940568519524436) (lf 53330676293661) (lf 53330676293661)) (node (lf 103367511432038939215151174) (lf 828759099465662500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473723) (lf 1026930672914726936)) (node (node (lf 837764100167843978) (lf 8560009900915381501960) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7181492323) (lf 127556637229126) (lf 7181492323) (lf 7181492323)) (lf 3506557) (lf 1026906483659014172)))) (node (node (node (node (lf 1335431) (lf 94563771777068) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 7305703361494888349704) (lf 16040468655) (lf 16040468655)) (lf 108203214782563847118798886) (lf 9060384792)) (node (node (lf 1302673) (lf 1117015860944044084) (lf 1302673) (lf 1302673)) (node (lf 106115691389105) (lf 7969669061156398088212) (lf 106115691389105) (lf 106115691389105)) (lf 974965) (lf 15436144742)) (node (node (lf 85232590957989897410068490) (lf 139654620758136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979623499) (lf 972878684648833046) (lf 58829979623499) (lf 58829979623499)) (lf 3260675) (lf 1026906483658555416)) (node (node (lf 12013838499) (lf 972867687720615972) (lf 12013838499) (lf 12013838499)) (node (lf 53332287234073) (lf 107763280150566) (lf 53332287234073) (lf 53332287234073)) (lf 3359067) (lf 1026940568519524376))) (node (node (node (lf 9463472261) (lf 9150503889449974857772) (lf 9463472261) (lf 9463472261)) (node (lf 97318457409680) (lf 8560262102494514708488) (lf 97318457409680) (lf 97318457409680)) (lf 7047274569) (lf 85771235786780)) (node (node (lf 11879456905) (lf 12885770304) (lf 11879456905) (lf 11879456905)) (node (lf 14161600707) (lf 8560009907512451268628) (lf 14161600707) (lf 14161600707)) (lf 1859795) (lf 1144016568389681163)) (node (node (lf 1279039888305586188) (lf 9150503900445091135552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13758922892) (lf 7453250302382673575962) (lf 13758922892) (lf 13758922892)) (lf 3522841) (lf 125351036878872)) (node (node (lf 1026915284114751620) (lf 5682263782215928414216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 122060489179290) (lf 12349472816) (lf 122060489179290) (lf 122060489179290)) (lf 3457381) (lf 85767678754844))) (node (node (node (lf 1630343) (lf 14630469684) (lf 1630343) (lf 1630343)) (node (lf 16644571321) (lf 84671790792716) (lf 16644571321) (lf 16644571321)) (lf 136355080077512) (lf 1105972)) (node (node (lf 46732801122323) (lf 704596) (lf 46732801122323) (lf 46732801122323)) (node (lf 1026932878649892996) (lf 891813891221798932) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16712130791) (lf 9060401236)) (node (node (lf 12819112095) (lf 109958277021768) (lf 12819112095) (lf 12819112095)) (node (lf 14698569923) (lf 127554087092256) (lf 14698569923) (lf 14698569923)) (lf 3440941) (lf 17046683672)) (node (node (lf 7046733833) (lf 7969669054559328321544) (lf 7046733833) (lf 7046733833)) (node (lf 1843297) (lf 14497022040) (lf 1843297) (lf 1843297)) (lf 3408249) (lf 7379562406379015110684))) (node (node (node (lf 1663115) (lf 112155958018100) (lf 1663115) (lf 1663115)) (node (lf 35738356244527) (lf 8560054939110678544396) (lf 35738356244527) (lf 35738356244527)) (lf 7449960551) (lf 12482723851)) (node (node (lf 10604437638) (lf 125358956118106) (lf 10604437638) (lf 10604437638)) (node (lf 48933166948361) (lf 828750302432985110) (lf 48933166948361) (lf 48933166948361)) (lf 1007707) (lf 1117012562409111563)) (node (node (lf 87046200935750735069642768) (lf 126450951569492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48934106603593) (lf 8560081973902582349860) (lf 48934106603593) (lf 48934106603593)) (lf 3440961) (lf 112155958018072)) (node (node (lf 26941055131661) (lf 828752500516749320) (lf 26941055131661) (lf 26941055131661)) (node (lf 1876069) (lf 122060286967896) (lf 1876069) (lf 1876069)) (lf 3408255) (lf 1144000075715477532)))) (node (node (node (node (lf 1335443) (lf 11543429164) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 891813890416492552) (lf 12819226791) (lf 12819226791)) (lf 131407277777095) (lf 125353386082328)) (node (node (lf 1433735) (lf 1144050653250650164) (lf 1433735) (lf 1433735)) (node (lf 12953526433) (lf 6125012668180596998164) (lf 12953526433) (lf 12953526433)) (lf 974931) (lf 16644104312)) (node (node (lf 8043492070650799079562) (lf 8412634134196832010298) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8043708269824413548682) (lf 7969885235038023893014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3383707) (lf 1144000075715018776)) (node (node (lf 15235080355) (lf 1507451) (lf 15235080355) (lf 15235080355)) (node (lf 15034163400) (lf 118758396592166) (lf 15034163400) (lf 15034163400)) (lf 3490139) (lf 1117015860944044056))) (node (node (node (lf 11074117765) (lf 1035922479141011500) (lf 11074117765) (lf 11074117765)) (node (lf 3959857203) (lf 828743704692031500) (lf 3959857203) (lf 3959857203)) (lf 860261) (lf 1116978477548142599)) (node (node (lf 1812111379) (lf 13422477384) (lf 1812111379) (lf 1812111379)) (node (lf 55530505183301) (lf 90169885884436) (lf 55530505183301) (lf 55530505183301)) (lf 991349) (lf 105562176667712)) (node (node (lf 10805813389) (lf 981890277923536960) (lf 10805813389) (lf 10805813389)) (node (lf 13893198023) (lf 6493992592248802672672) (lf 13893198023) (lf 13893198023)) (lf 3293467) (lf 12482723864)) (node (node (lf 1035923583015338118) (lf 6493920521460625080328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69825498701915) (lf 8560181059691454447664) (lf 69825498701915) (lf 69825498701915)) (lf 3359083) (lf 1116978477548339228))) (node (node (node (lf 79174032212100) (lf 868404) (lf 79174032212100) (lf 79174032212100)) (node (lf 11585104751532957909034) (lf 6125039685380314759180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 109412288167125515646877738) (lf 105557411659787)) (node (node (lf 46732801187861) (lf 15435874388) (lf 46732801187861) (lf 46732801187861)) (node (lf 927851487757353094) (lf 7969876226739257507860) (lf 927851487757353094) (lf 927851487757353094)) (lf 1693419988264583272) (lf 126452897726548)) (node (node (lf 14966579355) (lf 1117004865827668044) (lf 14966579355) (lf 14966579355)) (node (lf 12544308436063486623812) (lf 7305658340891777351716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3391797) (lf 981890277923356696)) (node (node (lf 58827831877675) (lf 6493947543058389352456) (lf 58827831877675) (lf 58827831877675)) (node (lf 193520556769312) (lf 999917876880851032) (lf 193520556769312) (lf 193520556769312)) (lf 3539321) (lf 900805693018800156))) (node (node (node (lf 42334217805837) (lf 125351037141044) (lf 42334217805837) (lf 42334217805837)) (node (lf 140200686117039) (lf 12349177868) (lf 140200686117039) (lf 140200686117039)) (lf 140203773452463) (lf 13422878792)) (node (node (lf 48929945346069) (lf 139652607492186) (lf 48929945346069) (lf 48929945346069)) (node (lf 119310502125765) (lf 6125057705276382412822) (lf 119310502125765) (lf 119310502125765)) (lf 2089087) (lf 1144037459715145824)) (node (node (lf 123708011454621) (lf 1117015860944044118) (lf 123708011454621) (lf 123708011454621)) (node (lf 66526963769431) (lf 108862657576996) (lf 66526963769431) (lf 66526963769431)) (lf 3260743) (lf 5772050456)) (node (node (lf 59926403915789) (lf 7969732104954111623176) (lf 59926403915789) (lf 59926403915789)) (node (lf 128108474425541) (lf 8560289168072744091736) (lf 128108474425541) (lf 128108474425541)) (lf 3539327) (lf 1116978477548617756)))) (node (node (node (node (lf 1089541) (lf 11543593004) (lf 1089541) (lf 1089541)) (node (lf 4362477615) (lf 107761266884616) (lf 4362477615) (lf 4362477615)) (lf 9076870068535266394310) (lf 85770967089180)) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (node (lf 4765294659) (lf 7969687075554907602964) (lf 4765294659) (lf 4765294659)) (lf 1007667) (lf 900822184887795723)) (node (node (lf 18143888236565) (lf 1008908577555529786) (lf 18143888236565) (lf 18143888236565)) (node (lf 1679437) (lf 127553416003606) (lf 1679437) (lf 1679437)) (lf 3162383) (lf 981879282806915096)) (node (node (lf 3557138469) (lf 6051162634893771505672) (lf 3557138469) (lf 3557138469)) (node (lf 52232909840411) (lf 8781650069469870669862) (lf 52232909840411) (lf 52232909840411)) (lf 3408225) (lf 774704901304713244))) (node (node (node (lf 13221798021) (lf 1026915280154820652) (lf 13221798021) (lf 13221798021)) (node (lf 1387172460461703204) (lf 6272568601973985820684) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 860233) (lf 11543085067)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (node (lf 125907840311491) (lf 91269397528596) (lf 125907840311491) (lf 125907840311491)) (lf 2023543) (lf 105560230330379)) (node (node (lf 2214846487) (lf 9150566950839874437184) (lf 2214846487) (lf 2214846487)) (node (lf 16040714439) (lf 96767761055776) (lf 16040714439) (lf 16040714439)) (lf 3522845) (lf 688152)) (node (node (lf 3288653861) (lf 8559955857719852957704) (lf 3288653861) (lf 3288653861)) (node (lf 140202833862875) (lf 12752191550) (lf 140202833862875) (lf 140202833862875)) (lf 3285391) (lf 10469670940))) (node (node (node (lf 109960827576454) (lf 1008908577555300404) (lf 109960827576454) (lf 109960827576454)) (node (lf 105015911276699) (lf 828752500785184780) (lf 105015911276699) (lf 105015911276699)) (lf 7315742765) (lf 9060401204)) (node (node (lf 10000416900) (lf 14630469718) (lf 10000416900) (lf 10000416900)) (node (lf 1646665) (lf 8560181044298291658772) (lf 1646665) (lf 1646665)) (lf 136905775325369) (lf 139647037456468)) (node (node (lf 1318945) (lf 1117004865827848268) (lf 1318945) (lf 1318945)) (node (lf 52232775720983) (lf 8781397866791225835556) (lf 52232775720983) (lf 52232775720983)) (lf 3522869) (lf 918844280247222296)) (node (node (lf 90068884478223274941366282) (lf 828750301493461000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709958062240) (lf 118760409858116) (lf 123709958062240) (lf 123709958062240)) (lf 3391869) (lf 9150503880653881835548))) (node (node (node (lf 6346382602072256233604) (lf 119852807929908) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1144019871287689374) (lf 118756651761676) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 139654017433774) (lf 1106006)) (node (node (lf 18143619751945) (lf 15301689444) (lf 18143619751945) (lf 18143619751945)) (node (lf 128106595131529) (lf 7969732112650693017622) (lf 128106595131529) (lf 128106595131529)) (lf 14093884496544365527102) (lf 1144050653250650123)) (node (node (lf 1008911880453079196) (lf 8412724223781565628506) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 66526426882073) (lf 8781695104366632828964) (lf 66526426882073) (lf 66526426882073)) (lf 3391829) (lf 126450682986520)) (node (node (lf 11068532859376786243596) (lf 828753600028393480) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1044961022799544484) (lf 94560952975371) (lf 9150566931048665137180))))))
set_option maxRecDepth 524288 in
private def p16801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8dc2b0825c8a8308dc12e45258ba216e2095c06300c2059c095451b868e0e9a22bc007034d0bde15282f705ad05b60b6854100f1010e18d831d054e0cba01dc03b0359009e01380430146321c22b85250a35321e092807882df01e42a0816e982702bc01a8c12990b02f40a581310229031e08a8119018e0eaa158c2b1055e12d2070c2a90591015601d80e100a905760ae827a990700fc1644c8181d6006416b45418a3a150263fc33d05b931f619e82da98ef0cf416b45ed846e095a295c2fd00b906ce29581b28bd30a9416b45e18bc209ea2f3c2a505b9179600781a68bc3086c28045df826e01fa2edc3f90595038600b80e0855713d42b9828685530aac15484b48ba7145c27c45cb815a00c40c145c78bc6168c1e8405780ae03aa2bec3230afa178a03dc0a300f516d621382e688af04fc63b40558076069a020c04100a91156276845488a713b422b445189da114a1d2c4ed08a10e8627783a485a713bc1d041df80ca077a086c0630219043e031810e80f3018403c4047808e0b4a16ac04705a906ce02281b281d3010c07440e78086039a072c04301c9090e25e8242848312f41204245897a09121aec4bb06b90d6e25d835a86b312ec1ac423f897a08fa26bc4b709ad13e627584f884af13c412b43a789de0e9a1d1c4ef07450976278825c84b713c412d425989e2096226dc4b709b50d5e25d835689f713ac27d44ff89d613fa1fac4b907e90fc625c83f087e712e41f945ad8ba616d22c5c5d30b1516962e985ac8aeb17842ef450d8b9614322b9c5750ae515ae2ba856a8abf15d42af45538aea154a2a4c5750a9114fe2ba853e8a5f15d429745a38b4a168a2cbc5a50b2d16162d285848afb16942be453d8b4a14f22ddc5c70b7515ee2e3857a8b5f171c2d744a78bda129a2dbc5ed0b6d142e2ed850a89eb17a427a45e38bce13d22efc5df09e917262f284f48a23178c27a44a78b92129a000c5110001143e28780008a1b1434000450b8a16000263dc03b01b5308625e8c2098cf13bc63344fd89d613f218bc06f062d021e0348086810701a4041431980de0c620dcc04d037106de02681b683d301b40f441e180da07820f1c06d03c5302e0368c0a83cf01b40f3405f8092017a040c069010101fe034807e810b01a404240eb809603aa02dc04900b5045e0358116822b01ac08a42d9809e0b6216dc04f05b5308e1568c22982b00cc60a41bd809a06f263cc55b0aa3171c2a8414d829a03ba13fc04b029a09fa16ec04f05b931de05a80f301c931d60558230989b01346264c7382a20f6a606c18d043206d2291c06d1819022629180888a8b00bc024854498e300cc60f427f81d6001c13f431b80de0c6a18ec06f063931be049809f045d06ee02681ba98db024c1184c6b811e026c117452981f214a2634c2a50591167604d80951899148600080890a42142a2a5c59d0a9503c602580f081db012c0764c6786920ed41d14c61813631820eec06503b9313e25b8c4e98cb08841444c6384e20a122b1c5ef0a8717842b145298082029409f816d01ca14a42a14c61811e08c262fc4e104a13176058823098b700ec06f47eb841608c2389c71301a203543f547138f02035c3894c5598aa1f2262cc4d718af13d42e785e10bbd315642b8c5381ae236202bc08f012a015a628c04b017603b226cc4b7068e0e2c26c4c4f8982135a2c8c5e10b21310e11382848ba3174c2e8458d8b1a16942fa457f8bc215fa616c4bd046e090227ec4c9077213f2610c237047d17ae2f685eb188516fe05385be8bb300cc616415982b203be02580ee8ac317b42b0451d8bb6147228fcbff0b5101ee09e8121011201ec28f85d90a3516fe034802f00fd015e01880568a53172c29445258bb214920dac04d036914d62df85348a63176c29845218bb6148208cc06b0231151605380568a5714ac2df8544836301b40d841e580de30820d8c21303c906a60d48009036131360c681b480bb012402e45c58912144e28985c489ab300426a4c3f809e0a9416c45dd8016006c0d345d589f6145e2f585170a2b177427a427f815a015a08dc06b023509f613f809b04f9065e61f8560832b06540cb84b489b30d642c284d90a2a1752625c07d065d312608581289887130462045578bc2155a1b3c4cb05a20d9a1eac4f507aa310c2ef4c4782d20a1a622c3d10afe310e2f0859e988313ac27e4c3f8bda1552612c2410ab313d46128558987b12dc26c4c3b8a7616062e9858098731334281458f8bda163a61bc17707c130d629d8c338ba615622d0c3d10ba2174c2d04c3189760dbc1a28356985f001c00c82c8985b0124180805c85cf28a451582e714410b5e02782d680b301240568058985715dc614c5bf0a5503c60ad80f0984f13d42d68c258ba6178a0c8c18f032212d2611c04f066e0b5a610c33906392b7602784e3099e0b72548cae715220d8456e4c1f815a060e024805682ff060c047817e983b0e542744c1b899a139a60cc44b182f133c2734c15809202bc02d4c1380920bfc02d4c11841e1202607c4f5050a177c2f0856c981b08540f24c0b83260782604c4ef08ba0c3c22a4c07896e135c1f985cf0b5717842d54c0589ea15442e385e4980713bc18783a6980317345ffc5ed0bd52ff625b84c506fe13620dec193042206f25fdc22508ca07ea26ac4b709a9) (ReplayFast.packedGroup 6 0x284a359c34506ad196611382888c03013c026804914022d5c0e58b828407080c58e8b930c02138c5ce8b9f0d6e2e4c2718bf70006003c0d68097011a013411886b30cb21b5411381a316a51aee026804914062d640e58b848d6f2e4c2718b9f17ee025c04682310dce089c35d836d0d6d1b9e001800f035a013c026804b17062c045a983610cbe068c3734bf7812e0234027804d0092111c5018b9104620ba45c286b1844e1ac25cfcb9f0d120dd433f4b9f99f2000c00781ad012e0234027804b04622fdc0e081c516d22e7c57d4cf9888e19da5fbc08d012e08c40248003001e06b45fb89ed044e19ca5fbc64f03461a325cec2030c022e725f7c1bf0382284a5f5ccb317cb194c11f4b5b811a025c118804d00921b2650286c916b52e7604b808d009a01241188a29172e07145dc4af7936603dc4e14a25838a040c55946c7938e03dc4db4601963a2e4c101804d09c61b1c3008b968d93072c5c34617809a012c0248617138a040c5434617809a012407e80f713691836026804b00921b22300c04f009a012c001800f0c1a111c0d68b9d144a180430b81a315ee0d845ab4b9d8006003c0d6804d00960124309865f0dce068c364c9e901fa2bda363cbe51739183630686c90dca0e3c36346c986f20df4364460d8c2a18341ba86129727026404a8b92973b080c0248a29173a080c0258b1b038a2ee414d8b4d01f2181258ec203009a000c007867f13a22f945cd81c903822fdc5be81ad088e2c725f2c67f0c0a28961bc868893a3013c0258049145a27441b08a24973b080c5ce8bea963b012c0278bef163a2f941748bed86c21b1a5f5c04b009e2f5c5e38b11173f0d8433f4b9d813202542738b93899a0f2a23fc42508fe26e40258049090303cc4e4447f8096109402489de884b109407c80ff1515109655380f515dd101e4e680f313751016006800301bd080e04a820301320f2c23f8405084a1a3a202c099012e013c026840509022fac5ce8b93080e2e7a5f5ccf917d610245f64cf9881610345fc447f89c22f42212c099012e013c02684cf08fe109267bc47309f117de14285730bed28560df8a1499e705a43394a8d81f203fc5464cef99c60b2a14cc04f009a0bac0e48b9084070a6427082029733276c0e389dc967b025c04682308c3f07240e88b388bf3187c2fc422f959a26dc0e48abc840733bc04b808d009a012c024800d000633cc59e8a2b17322c7c0e28bbb046208bc101829b03d62a0406f8b4f004e2b9259ec4cd19c6013c0268049167a2884501840b0d1d2cf62668ce30132025c046804d03a207245c2823108fa2cf2679cccb19df01340248cef19e633d65ac81c913e933ce026804919e3070c0e78a0299df01340248ced94562e640e08b7a853301340248ce7171628640e28baf05323396672860499d7186430682d10c2533a60e281c116cd339e0248a19009a2e2c04b808d046207145d74ce5809601245868a1901f22d12671c04f009a33861f484229997000c00781ac968703546544b3d9872133414784e4814f00240da402f805e029a295c0350a5521de5a181c516791f9e0ca81b4821f0e7c08740a7814e016a3d9c0d3050e0d642c0856e8efb05c41ee470f8b9216ec1d245958b761652315c10b1995183e307862b0e1e03543f3462b81a2035c3be460f8e5e1ecc06988768bf317e430780d70c01187e670861f01aa18aa670c0d301a2196266fc4d10a013376018805c8487128c1214cdb85720f941f84497892e12646684a3787d228da66cc5c90af60c9a161c46f07ce0e9215ec2bd0586007266bc039010d156625e85588b8716942e14a9b899e1392034c06f00d20cb2534c0d319a528de22183fa946707cc5344683847a12d233ecaa71536048451b4671848219762af85d71879194e2d7855a8c5f2a840908a328ab31564610462387ca0fca035c06f00d60efc1d74611896e315c21e84d68bfb09a42fe4607861e0e92301c43707e517f62fe86710c0e194c33e8237048215742c28cd30d0517f62fe86230c06035c308462381a6034432e45fd8bfa188c06a862e99ab05945564cd3868a0dcc1ac4cd186b2333e1208ccd8abe161a208c4110969332e22f81d704ba11442dd8566999317142e44cc78b9216bc1f84c8b99161142662c5130915330e2788574833713c40cd4cc188c6178a65fc2371849293e092811f149d32f628985c89927324c2884a5d99420d5a12bc12314b9020e01c808283ef12f42ab857503ee09120cdc45f03ae14542b08256833306640cd84b4997706340db4cb98162053c0504cb782a2028265ac33f05b532ce2308caa8bd717ac2e64cb1844a303a657c24709cd08ce20e81b68427168c2f141dd80da084c0504153830a07c40ee40bf82a602fc075422d846602441164cad986615ba655c3e307e532a61a2836d06b1038e2d185f481bb038c00380dc994f118428a42cf89761722163c2c700160b3a652c5c90a261232651c4e309520ff2650c5850bc5326622c8c98993f09c412d4c9d88be14542db8454993717242dd84528acb15946198c2c993311c422a4c9782260eb21f6c3ed0039325603180670a360d1c2c98c938b020d62648c4c118790c962318324991f0fb41f5801c82e305d40b880a083fb08940fe4c8d81ae04b2645c5bb0b9132261368286990f158429c45b98a2a)) (q (ReplayFast.packedGroup 6 0xe343c186d712c925564b58d2912a925ae4b0896b06f625124aac95506de25da6abc3390676021a6aac3e708de1142446c4c51099221e6aa888d076a221a6aac3b9076e21fa26dc4b709b50e361c88377071a1d8a612c4bd1849260627784ed1301354e27784ed11e5354613a85049a8f11646a3482d88b220b22fbc5f709f5353e0cf823e8843108c210833f05ad353623883a5092a13ea699c4ef1a65352e2b682889a8335040974d4988da1222182c5bf0609351e23288429a8b07cc122482d88c611944164c0788ca118441f499b980e173c251899a9a8712645f24d41897a14ec29f8c3309ea127c1204d3f86920b4a121cc33048534f602981069a772e2c0e28a189a730d244b24d3781aa0d6269ac03f059534ce1a38a5c9a63035424b4d2f8016060a39ac0d30e6934b61dc84f887db100c1fe82c507d9194e32982449a5715cc6324d2986e20e1c4a64a5d89762972692c4bb1a4a178a693c0d50e0d34962c28afc9a47333c57e4d21821204a2043c4cd0a0100de01b808699ff33fc27a4d1f81ae125a68ec18b0ced346e01b80809a170ddc3f04497892e342a1ebc3d706b932ae0d18caa9a3315742af858509ea12741ad487781ae21dc1ad4d1799420d7268ac3710fe5344e27683e508b6309e61383f28e1f13b41f2845b0e1d34460b282129a1f12dc25c8892997f006400580de8023004465f44d981aa136265fc0990639065e0cb85ec993713c425e8cbe970b16142d845258a4a124424984530b2a0e9a292c5151936163c5c244c3898614941614d0d858228da685cc3d0b9e155c2bf8a1499a30dac668441f88820fa420f4cc787c610a42308cc69a1311046844d0399420d6a67bc4c719ed103e5ca8489037e103a20fc4cf083d25be239896e981730cc122471781ae035438b49cd870a302a2dac5b513991c1606b80d50e093406656828899f7002c0d64cf981360602677c541032e30824b8c46f12e117ae2f58c3c99d7035c6544ce3872a0f6a66dc4b7097621ea23dc40b08f5326e2768c9a8c2313043084cb9844e3292659c35d199a0912600c43518013276266850498af0e041c1836d12a1302e1c0836d0ec52fae1bb8776942b0d6443bc4a5048116e627885b889b7315c26d461f88522faa0b7c0a302dd180e30f8876830f11843014045808a061a0a3c2eb1429043e0a3810e9803116c66d4b9d841a32e2161c45905852e562148cb2846708641194b8f8422302a5c2c4a1074d2dae03180650a8128461a08215014127ce50889f3038a2daa508c1bf0382284217bc33d05ed1b6609680d70db12d6627585c8965b12f427885c8962705dc1ee4b038882138c210841f042e0cf417b8c4d07fd2bf606a8cd28c07068c3014ab789da32724eac42b034211a4655499d841606ea2efc017000e06b2054c0a90bbd170e0c681b88a4b149461e4257933a095c59645b58b8616d24e6ca2b0b8733e455b44d58b86122223dc4c109aa13e223cc479013e11ea372c03900fd1b5e1b9837906fe25aa369c26702f5185602f805d0126002c16b446788ce0fc22edc5db0da60ddc36745db87060dc437245298c2a0db43094299837e270a0c5c04b0316012414c89cc85cf06fc4e2429985be0a640c582e7009601341758b1f1606176c0e08afc85cf012c68582e51625062e173852905321b5c17282eb03162f84270804d171e07144ea8bb08daf062c17385290532340402484e11a19062e17385291a06062a331c34706ad062e16f82e70a520a640c58b5901ea004400182cb0cc6338c26f839a8cc701340248b850cc6102c50146638dae03543314b85809228aa1ebc57f0b3e0f5a5acc2e70a520a6416f801100062d6426f8cef19d52d6616f839b05cd2c5627c8c011879294623083f493ab0a54128421384260f5a0b6c0a302d92676092811f14a10b9e14c899d05d20b945ef804d172e0b9c16f85db16b126760c5899d053203dc5c2499d809228a2300c0f5143114a60248a1905320bac027804d13aa2e2c5e981c1133a2dca14cc04f05322f0a285c1c517290a6658a8d0f0a1614a414c899d0c010a66294804f009a0a645ca81c5176d2c56687804f16d2343c0278d0316292da65ee82f117cd2c565f182ef17b914a614d8b3c8a17142c0278b488a17142c687804f009a2da2285c50b1a1e062c027804b162a02d459e82810a512da667d8b908c032e740278b690c01179600185e48a17062c08e85f8830f01940c3850a9a1f01240278a209a1b28545154d0b809601244e64d0987d20fea683c1c503962ac2682c1c11565340e2708d0185be0e6a67fc55f048933f62628c3c99f707145d942e7809e01241738cf985d20bac5f84ccb961607145824bf7848a2e7e32983f4973b08740e2860096d307045b44b93899a138a0c5c4050315197632e8c2c956f2f8c1798be68317062c0278ad88317062c1758ae505be062c172804d157e2adc56a418b809226ea0c4c18b0312129a5c2c3610c2528561718a1e940f0fa41fe444f942a281a226c44f089a0fa4200407b80c601ea5acc1c116f12d5e2ab8244956f176c0e08ab693ab2f0c4d7c2e51781176e00880030bb526761fc8cca9337155c11f4999933626c44cc8121135d266e4cd899d024627524cdc125023e266a58ec4cd09c91b9e1a283668dab0b44567447f8096012423f46b7844e) (ReplayFast.packedGroup 6 0x1b8e2cb86888ce30e4433846df99fa173c2bf8b430dbd1a5625582370cda325c3128ceb0cf111ee206847a8d27198c34b45998d12166404c809507961ba427986db001a000c30d80df0732035457346638d1216b410145d185ca2f821dbc6890de20ee41db86e28b5b13342cb45998dfa0ee437445978cfe0ee434d459381ea03cc4f344a789e208dc253442387d2013c02684228b13026404b847c881f0f8c23085ef0be217cc2d585ad0a26103a279c5db0db60db437944d9897a343a1b3c1c114490a262678b0283eb07d414441f79a0230b20fac4f303ea07dc6a542898aea14442b68c331a8a0a2213cc4bb1a2d09d613a8ba311e6239c13c890b098a1d2c46c84d910ad09e613c88af11b2239c3a582611146215c18acafd046e333a13cc74b04f21f240b1836684f309e418a88d904ea0f741df88f3072a23041b58695078a1a4c1e180a100fa232c15a826b105a34ca03ec07d00850d9e18a88d904ea0f741df88f311ce0d141b5874b01a62e9c1ac88a30b0e14fc09780710086232c03b8592862b09d41f0427984ea0f8413c8477120a164447383bf11e60d241d9836b072a230446c83150b120d9a13cc59111ce0efc4798349013e024413a86950d2630e41368279115e0f841b583951182236418a856d188516462668501043632722b7cc2f1949121626884770a0510b606b8c2c874700f4164431584ea15fc2c883dd07660efc479866305a60acc15a830b0652232a13ac74b0746242c21683150a0a053c280821b04ea09ec45788d9090a2c742b7809304ca05ea2b7c4bb043609b434a8693173a11f422088ff044e11844c98c0e890b0c541ed88e711b20d141b58275115e10b42808505043609b40af86950d2612140b887b30f9112161d1890b062a0f6c27083951182239c2168501067e11d4482842f05a22f9a1d1c42d062a141413a826d0e9622bc0af82870ade17445fe88e684eb10b418a82750a090c564738caf1216131418a88af02ee1d2c3e4837f18750c56657890b11ce131418a8caf1216239c26283bf11e60d246a983b302be173c2eb83a30ae61f24632826b103d0e8e25b84850746042c451857508ca164e131881e862b0c5461e4485896e164c2cc85970ba215cc2f184d7090a0a22657c3d9085a139c6578297115d33be6248c35185932be14083d9085a32ba629c17904f110b6266890b19de22bc2688905097e057c21684d70b9e175c2ab857318ca207c13582630f92228c42b8c53185933be47384cd12161d2c1bf81770f9212fc61dc74b04c2228c42b82370ce30344338427582ee1f243a5817902be1a54349827504f2228c1e18c3b09561334473890b06fe23640698ba719a623cc2c383ad0a7e348261dc1770f9209d445186930d2a05e413c83c30e9605cc0af85010676031c1ed83af06d623cc46c8ba7868e034c1ac8c3b189109e613c827701412e8e1df83dc95a7059c1e9495f88b2118c4af4a1b95a6286c07a8b0e96c700d402e4b6181fe03cc4e34a7384e21cda4efc09119f112061dc85c683f7075c0fd4425884a277c24089b886a308dc1a84a33974628cc5b0401d80de0072536ca6d174e29cc0f88b6c94db2d8c0f681f314d92d8e53081ef16c50d461388258822304441a8494d807e0fea0c7c4b1031e2532674c1550235115e00b8456803b0a9c00e4a8f939e2ab44de80f9151d273e4f289cf01fe2bca4f2c0f301ea279244ac8951025336e25e8cda9993085c0db4b5588d607fa4f7c19f19dd1bde37b89ef19d22d52620c23703352e060cf8c20941b24d4138891c912b21840eb88948def1bdc5064b15843206da4ffc4c11629158e1388c410ac6096a37bc1cb037e27fa378c6f70de20ed437545b9897a16e23c3c9cd0f0d28365c08ce914190aa611e82a8994b00f406f4b57848e1392211c441099e108a4b1c237113d25462708bc08d63062c358435186a20eb24a5cb570b811e2e2318ca48f03089c664476b867a0c1a18ac78106e20e2c3c541e592961dac1c4837312a1010e1968043062a07921c3c38707261dda3c0c96306fe1e026c3c36f07121caa4a5c9650f060df44a5476b8ed60dbc3c64b9f973e08fa321c18b0c8513e61a38345126d0da6264836909f1361626783951a8711142714d39872a0f82689c3951afd17ae1a38d388b2b1654601458d9a860fca1b4c58d06d1122626085ea88d3088c0e9445188e210dc23484b90aea145468985c10b6e12240f684508a1311b42844d6d9ada15526bac5b30b5615cc2e082851aea1222603c0f5161511461f2845097cb1164603462397ca188a6a4c225196215d413685c11a9230e26c1c74315fa237a1e4c33907910c8e18783229b0302b402f4d7f899a32ba6bec4b91a2535ae5c283f4999f03546674cb381aa32ca4a6c3fb007e069a3c3cd6b12860de43b047658f0e25341b987649af7111c5c94b0387d22c0a061c0c301d935e60298a289aef13442814d7588da09b461c4d7381e60f4a6b8c223091135be1128cc89adb163c1d1478786de0e243c34d6b86ea0e3c3bb4d69877233da6b3c2471639359615a8a5c9ac7005c00d83529a4703546914d6181260f2a6afc37111c135761d983d09ab7131446f4d31871634c26acc3e907fd34a61d9850498af0ecc1694bbd8012006c164496b844607ea4aacbbd037e2e6a1c6c95518ae))) (q (q (ReplayFast.packedGroup 6 0x7b453746df8dae25dc36b838512c91806586860115a108fe11f87970f060db43c643c982ae0f2236dca1b0db62a2c08189c88db703f407b89b8847f08fc6af877a847f0e0c5f541f983f231e411f46cf88b235521abc34505760d5a360c0dd08491a9e3538ba903e22dba353c1f303de2d92351c195036d1a6e01a8182808f03a461580468d2b083c23e4199833207a233ec049015e028217fc2ff16c510562b282588823105420842e597be0b9451444f389e619f2334c6690e9d1a4e07e8103020a2a0a347c68f03e207b4520468f947a07bc57d468d926a1f5406b88648d1318c43c246858d0a1a243d280d50f3d1a2606880d310191a1638e870101ae1c6216ecae1064228e2119c33f0466107400d82dc859b00fc1664045808a1462338c33f05b919b638887e901aa1ed2260c4c10cda26940e389a08cdb07240e88a64898329d426089aa8cd329cc39c46038c062e644f346318e2e1cd43dc45f3838607244fd422f845e17cc4df81c51585031606281148be718c40e389b4889f113c33685f30cd2113c33685f313d919b622781cd039e070c4fe4669838e27a2332c26901b9198e057805e86c70b2c00d83628cbf09c42cb452981ae309212bc2570a5119761788ad48c6307240e88abc8c5f07c40f78ab28c3f12e4387461d88ca32c230dc42705d62da2309c62f152917f652a8b2502462a822f9c1c903a2073c5a945db8246295a1b2c3650bb6267c0f689a48bb707bc0f889ec887309842fe4365934627ac0f98a0a847b006c00c823c847710e41b2408181560202066c23b019a09022ebc7250e7e035c38145cd9126068440945ad894608fa2d0c7ed01aa1eda2ccc72b0e16035c3bb425d846e075c12e459789e2303a2c6c95117bd16264fa82e916ed15e610b87e686cb068c1b24577815a05f2144cc390512021a227c577089e27e22bbc577038a07045b7457796ba072c5c442398472090227ec4bb097a1ca2279c57709e613f22bbc12509f9145e092811f14890d0623c847d0682141227dc4ed08b213ec2dd83a51a9a124428b44fb8be6172424784fa8a1f143c51a452f8016016a294ca3b153e0484556450f952e048455144fd94b2047c52444f382462ca226bc19f0342224a262c4c510a6067c40d44c58346068440544c1838a299a17ec2fd020a03e458542fd8982271a101c2fd020a080a260c0fb14250bf64fb80fb1385056e0ad80ee850b0a145b089b68553006c00c82a8842300d402d82fd07c1064e1f4844107f902ee0c982110369015e05d8056897f02bc3f544958062037a156c337055a0b72244c20f18da304223dc3bf07590ede10c81ba86ef30d4624436586ca12542c643659336135a1b1c03f035d0d662978586834b06946104333881a10245e443318296045216ac2a1005a143a151c2dd003606e209ec0ad07c1011e19882a3008d02de05b813d02190a1607f80f9151108262bf85788133026433f420381f22bfa0d9cc2d199a32a2072c26d1a51026604c83b304061a2432786050d2e2ff42e7857f168619e204cc09906ee18140728d510c9e19b418a867881cb18143448cf301ca023404a81810c0a013c024800d00060a14072808d012a060410480990c0a06cc025804915de27040e4825109c22bd2142c36513c203d406f8aa88413013c026804b15d60d9459d41b3841206cc327420986ee08246a8866c84131a241bc8095011a012c024800d0006060406f8a8e83671a241bc85a106ee0254046804f009601240d982090302273c14286c102d22bcc1b28b4a850b131432e4209809601242828697052213144e7865c836708dc0c58b930cee35ec222868d0d1e06260d1861e81cb039430240e784de0a12072c09906ee1a2404a808d00960de407284f313a22c8407c8b5103020a4428240e584060e6204cc09901ca134c1cc40e58cfe1a2407286650cd20ee410140e58b12166204cc405013202541e58689009e0134025859709d614a425b84c10b5a32442e68bff01ce0ee427e89d117d22e6c5908a9104120d8c23d80b5029203d407281890365039e29485970b5a32442e7857f0982101404c80950796023402580490cbe039c1db86cf0c262a3c06a817d0cba0d6408e8343097d039e0c5804f009a012c0248be917362c845168ae713fe122423d833305aa02d40a480f50aee30a407345ad8bb614a634485970b5a14a41dc836d04061b6a294c5ad0d121b3c1c285288b5b165c2028099012a0f2c33f8689009e012c1dc820313a22c8454880f50c35165e33486eb0d1218741bc85890dbe1bf22c4c6890b2e080a2bec4630af913ce027804b16222f5c1b08bc686ef198c1bb85db06ee13cc374437786ee162410186968b130ddc34485890b5a1ba22c4c58906ee1a5a2d0c04f00962f141b28b0e8b131a241dc84cd0d3512fe3188c970d4511fe61e85d70ae619621bbc377011a02540c08605097e134c61e85cf0aae092c006800308fe032c06d864f185a0994336437786ee1a4c34485db097e168461e45438216319a1bbc64f0d121a4c371854306ee0e443094543876612fc61e85cf0afe150c2c4867f0c0a189434a86708b1312fc13086a7046e1a1430986710c61150e25f8c3d0b9e150c1d985890cfe1a161da86848d4f1a8c1da86a68b1313442558c97075a04242c4850704da19b412cc23704b1) (ReplayFast.packedGroup 6 0x25c45a4099818e0eba04bc8470e760c5445b4095928e219c23080490e51013e024891508c21ca442e404d80e204ea025c44b16390126276885709da252424f894f1a461da2008c3bf07b5003e1df8500801b119c5c283568007181408280030022003406f804d0132003c0258049151e03a40bb85f9012901360c58097085219da007c00f0006025c0d381ad0846062c086804d009209ac20285f9009e1b2c30c8429088e03a4117404f812e003c00181ad034e09ac2fc8405021a013c0268d1d0852111c56d8ac108162ba2086c605020b19e41b9867e81d3004402580490db60a6c54740db88ba181a05cc3d1090e0ecc236850081532df451681c11735025e04b8098812b01340248095015226d40df89b6815307040e58abc812f025c312801102ee09346724097849a1a5c302811d00960124006800301b6193c36d836b1a3e19e204ac04d00922ac44d981c51565023655e8d05136d0046673828518be02a4008403b980e2b2a008c011009200ec4fb8805167a284a01dc03b038a2cf40f0403b96b600463028097007602a462e801103c207140e5860c8023025c01d80a918ba013402580490022271c023c2991389004604b803b0152317435d809700760254054810518ba02340bd8131023a013c0248203037e283c4eb836101720514024804f141e062c07480470a4e27cc298810d073a0042101c097007602a462e86730092089c4f641058c0a025c02580490c2e080c62e8105037e2bda101c10301fa070454241058096012436340a9801e02a400181ad050a08ac673403b81520a143028ce700960124007810500761ccc4064105967a1814026804b00921bcc17e810501f60b9c101403b807608ae223825081532cf40c58673009e012c02480a90456089c4e38bed141d08ae02480a90d6e19ca054c0a90c0a0034115836501ea1ac40f08acb04d631ea1b2c04d0096332a115c0a90ce6089c30280fd020a012c43c8aec815318143398097011a012c024822b0c86088417e80a913ba2bb407e8b4083c3181402681e101fa2db40e08b8683c301340258afb03822c02054c095011a05ec32180970456181402580490006003c2f2826501520784015c36514da03f40154285801e000c142804d0092023404b822b0ff10a160268049012e023411886050ce6012c11388790c0610141424879812a0234135817a905b0e7418b480d8096012434989c101ee26c2402c04d0092072c0df8a048b5b16ac2ab85ad030d1fe60d3844e88530e5404c43f187c610a41f847f38972331a2e8ca2b0ba22f9a3f7c15b02b232723f5c2c107f50f261e48241093e1294681461389c612a41ff45fd8bfa184a08fc11f02460484555411f9472047c52d47e98ff21fcc1dd88048bfb17f4092811f14850dfe443837f111107b60f68a5e829304fc0a48b468b2f01840338a4c89f711c427d439188c6165a11fc391047d1f9e1a48932879b140c1e6444998e60f8217cc4bd01ae33fa036c06d1421097e225844905f2306a062c15504be03121bfc891077622021b8c37f0fce1d341b887408fcf0dcc1c588e886ff1cfc467837f11b518be51c862f158d1f463178a3889072fcc2418bb884fb09f45df42f5845a2eba104c36f1862082417a47c988c21ca2387c1a3086e1c3a3dac4630a291ca621b87288f07110c50343d38b3e15b40b48c4701ca0f4a3bcc14f0bc11cce34981010d1303ec4d6420b836e06f410582068c6318c434487ef01a221f2369c26b015a1b4a396c10b1ada30b236bc6d70ef2035c3964377985a058c1bb45a18e66168406980d110f51cce3c1871501ae1cca3d9caaf1362074455247a5955e164c57a4623846e068c311479f899234b20fdc45f03f502de08f80b68a4b13bc292462388b6188a228c4eb08a10f2625d8d1886f703dc4f241e586f607921d4c3a907911e363c682e585ca0ba41708a1e8f1b2f8c5ee82ef14411e1e1608328842f085c0dd477b87c61c742148b8508cd1dde267841f19c2303450345e78612179c1834765888a2a6a243c463090d103e239840f19ed1b7e25d86de8ec71194288473988ca25aa1aec0d706b91cd601f83628253035c09441ff80ee30140ff44d5844613521c3c4b90976251a1bdc73506f60e1a39ac73506fe0e2c4a147358ec20dc43b1468f8f0e1d944a2877b06fa2582015c02b0d1e28fa0c0c0b10301194e3298b948e63068c32981868b2b0c3c2ca83a48e5712ec64944b7896e3162394c1a307e712f42e484f50b5e157c2d683f28e3b0db41ab471789d63492388c0d101aa1f42387c237173d1c0620c83b68dfb13441e184750a0107be1608402807b00f465f82ca805701c43478af903e62c1a014c07103de28ca010c021005200ac4f842b185620b5a0aec21702b90fb600b801b177a0fb4165466d8cda1bf406980d70e611bf63bf80d110f117862f085048d9f075c36746f38de61bf44ee81c116711bf60e581bf13b51bce59b89d9038a2cd2019c03300b9135621b846508e613544ea46f1897a303a2f9c5f317422dfc0e08a308be717cc50481cf16bd1bae6768cf119e9119e15d846683ef058c06881f68dd3118411d42a7865e0cb4153831c8dc7118c6b246df81a6324a36bc6d70fc6034443a46d781a603543d843918dae1b7c1c5839112c101be0378339196d1a9e3538a7514c6)) (q (ReplayFast.packedGroup 6 0x142e111882680b7001402d4321864218621b4c851109621341b48724839307242858a27038e2802285c1d10a1507265db8a0f03922e0a380ca2306be272a0aec70102b90fae1f58cf6850b089c142477d897a13c422c847109f6330c28a85ef0ac213fc1cf83508beb067c1c1436986da0ee41a2879f06d217bc2fa857f0b4635cc6694779838206fc50b8c13175911d622c847507491dde0ce838283c3078416b476d81ae236a38dc4bd19fd105e20b8cb48323358c0c8469381da03bc003808f03051a2611182270e35053e0a7815119390d9e081836701fa2a1a1bdca8f0d261a241bd810113811a26349868913611da63b48b088ed725545be476981f62cfa3b3c3d906620eb23afc05f00ba0244053415d98720574043475b813e31b21efcc7d07be0b6a0c0c18101363172211c22f08461d6c07b8103138e071c4e2475b807628140e38a128847108c07b810313a51d5605d899d040d16560038594827b04f402f420d841a30e210bc217076e30e23a9caab13c603d4578452f85b60b64049852e8e9731f465a85008e6718c4239866c8e5312f462044e588821392045c08b010d047e08f8b2b023e293c54e472799922c5461c471988b20bf238acc7d055a0b6415783aa8e230dbc17e43059a1a1e1c1608305065d1c3e27783b50b8d1ba62328cbd1ae11a8e1dc80e2865b12ec25e886681c70f440718cf6836f06dc6b186a2803b007419646039066035c3d3451f834635f225bc1a303422042240c1a103461c6223ac30b065111ae275848087d7147c1f542438972090a22dcd7d10ad090e288824308d501be0378602878f0f1c23a8cde8867006c67d423b88661ba425b845b047512de374845b09da12da374c6e910ad1c1e13a890c86b70aec1ad470589d61442074c48701d1171e23185c68dbf118438746d7823a1b5a36dc22303fd1b2e06b8bf68d9313ac276897a87e30d141f846bb95762b340e589be8d6f0bec1ed44b7911a12da358c4630919110e2218d58832b358c0ca432b8a8a0caa34bc52b0a8a0cba321c2270c8519fe491891d06da248233cc57f0ce519de21889848ce7167c2e080b88c9f118c4ad448584ee1212321c2231051186e30d87e106921f8a312c8330f4e20e4036872289670f9c08584b28c370d1c1a287f08c33200c3f6836d0fed185e2328d6e8c1b163c69f46078ed6179a045c59108f9016e045805a8c0b0ad43b94525861e1492301c33b0a01101e5468406895b06dc66484ac8a470f6422541b18a4606c428145d582b2056c2824119823205540ab850486070c0c19445978baa165c0b488028b2f1d6c2ea87d480470dcc03640218042298401189a88ab3165c38a40f981f215644df40e98ec203a43b345fd88ca118439045f98e821cfc3a4873d0e8e1dec3a245e58bca11c44b745e592e225ca2e9c4eb0ba5176e23889748bab05940b189408b2f1e5c0b3875a88d712e4613442395d211ac51742f380ee2d52178c423133103e63d280ff01f22a4a176c59705e20bcc1768a1e85bb0b7456a45d1936606fc4da459785e22f841778a2a8b2b00641654593964203d457342f197be28a41788bf08ab3164c4e944238bfa070421141c58d922fbc4fb81c516d9107620e8cb4807715640e2803a8ab32b0407a8b048a630fe43c6436387f20d8a27cca0305d22e420bec091013605f20a3c1470ba1136e5e189af1431120e2418bf089a731f465a808688172f2c5c6840b17b507761dc81dc84130ad410444c7856a0b4410444ad8432140a18ec00b06390c0e156830288cf13e4233444d877e337a201c4590ae90dc62268402820b04142698370820b04143a588571a622362234c05308d1041621e84590209129e38287110ea9103e0dc800900b9041627684da812b041404a87ac835b01ac0d643f1897a129a0eec4c7081d004e00981dc818b12b406243eb88c20fc215fc3eb057d149e031859683eb12f40fa451789da322a287c4410eed12ce22e8594881f10dc2074029843a00a20eec00903b90b5603382d4870713c42ac432186420e0c68540c58966031423d448785720adc3b6446b81ea2c8a233c7e71261112e3bc8504835b0efc37e8cdf08ee06b2214c3190761108e28785170bb62c9a202c0d50e9d0c161568304818b0efc0628504828f186c0a38a2087db13c4276882287bf08ac1ef42bf857e0fea1e0c4570bba069c1a98190854b0fa467082a508410e1e11680b286cb0f041ee435785d626ea1a0c0930bcd0c8668a87e4831f12c40c783fc85fb035c39542e7811e358215ec2b30d650a6658680f9143107fe23581fe850b30846568c62849b13ac2ea423d8682140a0fbc22703ed08ae049809d02f5084e1f18730840729dc5e683211781046e674811b078a14120f0c23d056102560828d2680db0d1436f404f809e098404a4003800601b2037c00300dd077600183ec835b000c3be418b8006323a0b8c00318a50076001801c828b000c15e412f8006077206fc00302e1028600180a0812b025406f804f04ca1d4c4968461070e012465087cf01a6334c495410d82ce196206fc0df009e0e1c45e8263009211842f185850a7a043409787290e4d04be024816301a604bc669886903ea20aa086c0490e0e1f6469287ac820b035c069872681d30aec3af40df84ca013a063c167012f118c109404f809e) (ReplayFast.packedGroup 6 0x38c21384e7095210040ce8335068f252c2104331848611cc27584bd09d2109c1a3826706610d1e12180e304ce1314329433b91c6135419ac267102d0cc6374881a8487305c19a88fb066213a460b8243088e22fa198cc1711ca0dd45e742438662038c2748427182e306c48488fd034613ac2308242866f30642744335866a119460b826710390cd661b833109d2305c60d8335088e235c48488e509d60d143e38711117d0cd660b8c1b121213ac19880e309d2109c19a81a304850cd660b88fc85e7088c1794333857635ac1ad4331982e2152195c0d30e49038e07183330656035c06a87028657038c19887be83bb234c0ee832b11a9038e19a8c17186e038c46788d30e7e0de43ec40e3986e0cdc199833501aa1d040718744866f0ccc60b88d701aa1d22199c33106650cd660d885b080a2372071c3b906da038a199cc1718361ea442d8855186e11cc1b443318fae1c943eb80d70e7d0cae223824b11690c8e429836d188a2d0a18cc19f10690bfe1da8800841f089c3ac4047811a0d9c10780f7008d02360468d070ba1083e1b386c6841b083c10642bf888e2c72006c3e300190ade3b48b41161603cc5654293857232ca125c3750d4508ee53c8a7f05de269a10dc4cf1a85053e1ca8447048e13a2089c2270d61004e1f48441090a053c1ff8113002606d210cc4ed080503d622c861081d3183c16f82b7057203a43ed80d110d901be5148b1b01ea01ba0fec3951af507be2238d3903de31c40fe421589521faa0fecd850b99076e2e1875483b30bfc195411b801e046a060c0c101d9074e22e8322835f11940fe41ad807e0d8a072c0d7068e042c39680e5082905ee2208d58829f110410c82bf09ad037e46288bd01be109c45e84bd029e05ec22088bf08e606b440a8267114e089c46084590b8a2d620d6c7bd009211940cf82f9116905ee0a787bd084e230c62785cf0aae15fc0bd819d06e20acc43b88b482f71ef412280d71169037e06f8179820a230a06fc73b0092037c0a787bd01a205de133881502e712f43b1819f1815053e1358265102a22642d288c081bf2314123841f117e11cc21880de81b70f9c06d4141891e17da098cc6b01dd044e2678441054a0ffa06fcb1d08f101d6230864e80e70c3c22e810b19de105461681410ab615542ae85bb0b1e158429e8c030742150409684a106960d340ec81db00ea01cc1d283350a4103160178b63065d004642f8963002101be56884e115c501ae02981a3044e074c2d6854680b303544694011923e234c6918750801f0164007810500d600442d0824b15a101ae06e800f835a003a008c00f00220164226839500d61bf423b806f0142044c5d184d101be02b406282b1048e04c20a5c6a70c5e10d43074131963a107c20c8411009e0d3c26d8d350ded044e0588ba280df053c1b2400f974601ac1df800f022605d4098847b075e12ac10d806f01bd044e06e800e81331c8c40980d51065003e02c83bf01320ebc1d5814b0956178410d800f022608ac23e409980b20efc04c80870496003c255847b020a04cc2d08ad081330cec04c847c82e3129c3d540998122086c255847b01360164099817a80b301ac1df826104ce01645d1817702e605c43f081790132028464e85050a0e0c2c1078215095611ec6428331002e001c00c807f06320f6c1cd81af05820cba0d7c36b17ca06bc3b6862f07da189411d883f098620f202ccba3078e0274049809f04ce0efc130817701320cec19b8d5700de0f6c28384ab0ece0a441498017000e3324199805908790cce21e8301066510f622b86f686672f4c199843d120d1f9e60d82911939197e113865e8d2b110434a47e587d2281c3f283c08793035c1e44599812a19b416885988f231e444b4838912a51f964a683fc8a630dbc5e2450b982a14c2240c4810a151f860bc8173090a1bf405047d991ae1a8c46747d781a6034442543bb909a216c1dd884e8f9f1e5c30e472f921211bc486449b886e126a390c4eb0f91135e68481930a1e00fc634449b88c2089c3e48d750936061a1d6c0bf02b6030c1d6425189ae08ec128450b8e42067c39742518a1608b41288bae89af08b432181a909ae09245b3445b87e6116a0fdc941130e20ec49181fb111d037e10d80de8ec30414321421b877e003c10d85048c57113c37b84450ec1102e11b862a86672e2c199840a8f5b0fe437b44b98972329a1a9c5dd08ae0d4a23cc47917b51e962708bb48ec3138434781c48d2b133c2714095812a1d843eb80d110cd17ce2f98695089d1b9e1b786e68efb09c43be43cd88de1e7a097c12f00060f323cfc105121507d60b181f51a811e5e13685050a060ecc23683d50506122a2fac4650be90f2625d83c88a2f12f42768517094630923b6c60f04761682258c3f9058d12be3b687ca819312bc25880c88f0f2c642708b168b9b0e543038ce285d72d3c5a482eb13c500160028015059113e627c8b96851b0a341ee44d78b9a135c42045cd8346173239ccc871919139623282fc884311946b84197832e30b220fc4cf09c908661f48441099e1084626809f04320b5c20f46958eb61a521e9c0d5070a0f4c110c5570afe09042528d3683f708840fd4619897a330a2d2c22303f5153e0d187390a9e30cc2d28d4f0946061a0fdc19f03f631e45c0450b844e142a2c4c58916f1)))) (q (q (q (ReplayFast.packedGroup 6 0x2942071ccab11f100363c98771001a1e5201dc05506f60a6c01d409f802e04c40d0809f035a038c37541ad858e0bb4027409f933a0edc04f83070d1e120a0d0c1a1035a027c18341ad8056068413381c9038a2e4c22781ad089e177418386070ce207041b68482839331bc2f341c5826200ac42888d30e8a0c54130801083831dfc3c285e508620ee45fc41a189c612a400b82430e7607042e183fb185e329407681a08383015400b82430e76184c6178bbd194a03b40dc8046835b170c22b80ed18b6068602a837b0536108a0bec69505b21e320acc7e907720bfa04fc09f099e106c27140d381a631da0a8c2c701ba1cec18c873f06de2b5c2438604818b014c1be89bc814f1cf4104873e813f06ec04f82a2802f04c400b407f83de031200bc665014e1514015801700fe1c94428837904d205440ac815702f9056600b80a704d205442a2802b00fe1c94428837902b22e4c0ec83a902fb095c3d4415985ce0f2c34d8339065105460a88576814f015400b815b00fe1c94332829706f5026e34281a10c1d005e00b83ad00fe214413480dd00560154392837905160a5c64e80a7077218c466a87b8802f09a406e802b00fe1c944288379002e1514349809b014e0dfc1da84cd1aa21ec408c8256814f2b9c59080f316a1026e01580550e4a21441bc829b02fa1f9c6388c1f06fe029c3b54017805601fc392885106f2099c0d6815901da03bc64e801708ae026c1bf81b5015106b606e802b0e4a21441bc837b0fce0dfc2c981c4811b0c64571407f80aa023403f413180aa023614b83e080ff099c098807f011a06a203fc1310436099c1348665035a00ac26281db03120c6403f8744835b111c651413184ce09a4332868f035a04c40e081c903b70c6455c41c9833e1a1456581cb037e26f42078ac083831a540dec4c515722db41118684826319941348267035a0154347829b0cc606f42138131088231ac077837b0bfa120455c898f07e6183a098c66504ce01543478269035a198c4ce8131008e1cec63782db0b1213e40cf81c10d0a26f20dec0550cc60a6c27184cf037a04c41bd41bd8cc6090c39d41ad80aa17740d4845700661a5407682d9035a0a6c1bd873b0a16090a0d6c5dd03521a5416c85c30066115c07681c9035a06f20e4c1c9045e108c2cc40c18186030425a41bd8d1e1e340de41c5863226f20dec73b012a00ec4de418986e60de446940d3867a31fc2228adc80ff0de43a386530e9100ae134807f0056239c1f28731056e1d02015c02b099e138c22088e280ff09a406e807f0056133c2718445116e1c940298441110621cc6c382b9137a2d8c56b407f84d21ebc03f8724805700ac426407f81a621ca015c26900561d0447288e30f820f8c06887308057071422384e309520ff413481c501ba111c6bd802b033a099c22b80ed0e8201fc63886c903121ebc439880f10de12ec36d4189897a06243fa89590db620da0c4c7c101a2077203fc05504ce1d0422b80ed0b8609a40e280dd088e00ac03f818905360dea0c4c0dd045e130421186850e1601dc3b7402b838a00ac046c447042a138a015c33b00fe09a402a8267109a0374015829b102e06244bc866d0fa2153a015c26901ba099c015884d04961a4c13481890f1219b4184402b84ce01fc015808d02620cda046c07f00561d040de8c51029a02320dec07f066e00ae0de81b90b8606ec4ce81db0012005c048874101da060c015881680ff0714134854506820cd40dc81bb0012024403f4341888e138c25487eb07fa0d0468d4335866a0cee13381a8866b15141348335066f09a402a80dd0e82011e1bd829b008d0cd607680ef000e023c03fc26700fd0cc639281a30ee50c662eb87d70f7e03543d4408d811a1bca184caa1157203ec54241c58e8209a40e282b7909a03443e041c5916e09a40e282b701ba014c4de838f11c10ade45b866300be33740198693012202b40dd82b7157e06fc470838f1571071609e88b700a609a406e89bd0712233a046c1c502020232023c04703890b360d4837b0e7612044fa8b7505de2de2125c1a30631090e2da8c3f05d906264718189046e098444d41dd88622ba454980fb155d038e21982cd0611015602a824309d2306c426885b01c6214c223884703ba33dc2f8858b0dce212a0eec055109a306c42d8243108e092c42882d1182e0eec38a8725027a0eb4029870081c7015460d885b04861354133880a80ab0cc4121805501c613a40ee844706760d2c19a8cf70bde155c616826111410cd61d983b90d6e23e20eec33100aa0acc12181dd066a0fac1d983da866b038c1218055182e30fc0ee8c1b01be0cc42748427186e11cc06e82670daa205c0cf834683bb0cdc1f78c1700aa30fc198824309d20cd460d81dd01bd0cd660b8c3f0566090c07184e9116e1d0447082690f8205940ee88e1119e0e041eb41dd85a214c40ee433189d2306c475834d07de111c06f83350486306c47584e9088e0fbc06f82d1182e0cc21a6cc1b12060d2e12180e3042501561218c1b00aa23ac1a5890307c6061c2d8858511ba2bf43a7434b983601544758243182e13a41f7844701be0b44198833586de2372198cbc5196a1cbc5ec40558486038c27384a9182e13a460d833107de111c06f833504ce0b44134840100aa177416c8ace866b13a4198824308e6) (ReplayFast.packedGroup 6 0x234457e83150afe167c456889d06f213346ae8d50810303541104029946600a40f88b6680eb04143a6406f820a241a033c4f10f91019640384711011018e284848a8057093c06e817f004200aa030c4bb09e9015666282ce80070414001809d0ce9000e02a80650c7a0194001805500c601842ff816301a2049c29e85710cb10196032819f0ca1019632884bd044a018403281f9093e030a001c0030c4d0156031806700de14e42c7807500aa1a1a037c00300de189a03ac51b074e0d24368406f811a19ea02ac06f00aa19ac02a80750006027400786210cae214409581670a7a196c2b88c890151015602a808100de098c3574055801e1a2c04f809d0cea19ec09580d700a9027e04e80030c5201bc31d800f0c6601d4266862d07a617ea040c00309e2020431084bd16d615ac27a800308b218d2040c08100c6018404f800f10a2029c469409f80de018c03086e1013e15a429e8c8d0cd5027e037809e810301bc040807500c6019409585390ac22dac12d826d0cb619ac054c12b0a7e169c64e83b30cc20db45694081800602740318061010218a2053c73916d5020632b8b6b0ad214f464686b480df098c040806700ca32642de856b014e027403740a780ce019464c85bd0ad6018c64f866e81030274131800300c6018403286350d561afc64f85690a7a1b6442b40758df601d404e86c3000618e4033806509da116404085e30a2a14f42db812b19321bd400786fe810312f433340758dde1b74001863900c60184040806300ce14e42c7807480071a6404e800304ca030413580a90cde09ac05380650c7e018c05c84c90ac6031205cc6b904d618fc13880ec814f030413580b9014e034c32483b90c8d034e13580c10172029c069801107721a92069c26b018202e4053806300ca096c2b385bb0aa215ac27580d301c503b6031806504b6159c2a88061035d038e0308065035e1afa069c06700ca117c229849109e9029e031806100ca1b1432680a70d5d02e6060826b0172038c1dc80d281c71934357806300ca27bc33540a7814e096a054c06100ca1b1432686af015219aa069c06300c2019435e86f9113e19240538c9e818b27bc32b40c180c60194060826b166213340d840c181820ea464e859102aa09ea060c26b099a018c0338065018206c459740c184d604d4266806700c201940d88a6a81731ae437682710d49027e5b5866a80df1a745b58656800709ac04e806f1b0a0e54132869100c6018403283e107b611240ba81370266291c2938003171e294c522840d055a292a037c06f0cae18f41328655018a196a037c2650172027c06a806f0d3e0e24060409f84ca027a060c0c10cae18f432a80c589e212ec061c06100ca06bc2328c048183019c03080650172035464a806f0d52190434e800f0d5e06bc2a685b719321aaa05cc06100ca182c2ff860901532dac053c5670aa206ba04fc06300ca19144f786a0813b1a6433d800d06d602741348626813b023429d8c330b02027406b8a14813b1c945348660811b018c0308c8d065604b2040cc8d0ccd01d628d86dc80df15945b540558a7616046548680808f12f4688403b880e1d4a015c5a1154d00862cb8558802f09ac6a3400d801a086c010875f001a133c27180210826106c33280170262086c34a82c70d1e1e3439d80c100dd0086006821b002e00ac34a802104d20542010c00d0d2a00842ef80ed043600cc33281310d1e00ec514402184d2003410d80210cc61994098868f0d2a099c0de402180ea199401580550262003410d868f099e005c315829b0042030c05f80ed01de056c2ea813b05e2006404e80a908520562010c055026200ac006862b051e0a6c10d868f00ea1a5400b82c7004219941408047059a1cec0a881eb16362d3411d811d029205b203ac665001a133c2718427002e086c34a82c7005601542a2808101da011c03a4081826200342a2862b002e001c134808080eb1cec17280a6801b1994134802b026200340c4808c801b01d45c984fd005600343498131002e027c5f88b1f06be0d845fa8be701a60b9c697409f88621e543bf87750f3a0db4231846a80eb01d40988017088e17e203ac00d02620174019868f001206e45cb866316f206fc5dc400d8262005c015809f084e003422380750172234c3a280d51176031465f83a302f902e602a802b002e04c404f842709ba003422380750d1e02e445f8d790e9102e600b83ef005602e439d82d1014d02e601581310d1e005c6bc88b3116a037c33c8afc80eb1a3c392884b00ea211c263884880eb35e4435400d80ea212c42980750056005c098809f084e0034424877b10a901d601580170262027c21380e30172061c2308074830f01540158131002e027c213800d01c602e42fc83e309ba061c2d485ab17fe35a4463802b0262062433988dc8173005c09885f911aa00ac0988afd0afe167c2c1851300aa005c04f8427001a0c8c1dc8315031213740d089270172245a0d0c02b0262015400b809f084e003419183b9076613746a8890281c7015401580170262027c213800d09ba038c4b6879906460c541d983b9124a35444c440e3802e04c42fc802b002e027c21388d708c2068c1a280d50666232203accab0b62161457e85f8801b2144469800d031217e2006c075001a2bf42c185af01c6260c4ae81a30576)) (q (ReplayFast.packedGroup 6 0x14141ca8049003a003c58e8b571aa22c4c148828f023202bc076805d014e00240f340af867e0782053c0dd03520124017811f02961e8204ac4bd0f01009e00784cd01de046c1328116803b02e4053839500660e5400e84d30dfa17a468480a7072a007426986fd01290076266801d07b214141468174803b09ac0538205014e003c2668191072a012401380ed003a00fe0098132804f029c00784cd03220e54024802701da0076163803f0b2a0072013c0dd014e0e54024836b03d603b41fc8b1d05d605f4336842f0fde03e42cc8787004e29f2053c00f014e030404980ab054e02e41ca80a7018202ac05880af0452024c04780d10bd2308c16b8c81003232fc135800f022e359c270815881a302e41ca8049014e030405580b1015e08a404780ed058e2ef46178ca5032609ac10580eb018605f433685f308de3152061c04901da13845688b7317161b042cc87788183029c10682670461029e00784cd014e081c06180d10b220302068c00f078a04aa062cbd116660e7c5e640c38122029c103800f099a030613180c281532b9432e89ba814f02e41ca802f099a098c1338b5709c2057437b409d89c21bda046c00f00d5020627680c480d7213c468806b033e1d0c06a82450aba16146c1406b903209ac3a1806b010234c4468406b80d602046ad87b110ea058c1c5847e80d7029c035808d010213ac07a893c810323d442780a7024201ac0248081029e23ba040c06b0e420232035c06b013a02a436b806b05be029c060893f0f2225a40b18080818b116409740c187260312054c06b0f621ffc1c980a9092e1f8a035c0d100d61ff405387d301820b7c09087f106fa0f7c1688bc5085e014c11380d280d7029c06887d3018204c434a87fb086a01aa068c0dd02620344060812105be029c02980e3071222a40b181f70cb2246c2b68557048a098c0cf883081c704f44de40c18262029c1b580a9020e038c06081631152119c69b83150b0e24442af8245033e098c41240c186d604c430d87e3026e1fec0bc80c10fba13ac371417980a604c409080a901ba01fc4dc843f09c226fa071c0a701c624da040c0810a5a34f2083c053014e037409880a915a2137c270836b05be041c2968557048208d40bc89b104560ac40be417985be3604555413190fe029c43187b102c6014c43a813106b229a2098c8750dae0e2408341218f86029c42788ad11da12f4086856d043223ca08ec36b025d02a606880d50fc5029e05480a6818b1f0c68f88d08153237c46880c5068a00341b5811d09d6099c13080a90e1a139438f411d89d61ec4392887510fe008c23282671021037e1168643049229c204fc3551935025621982d6809f048403c4049809e012406f87c9108d013e0bc804f099a0254684850f0512110411982a4812b22fc4238095118204c406f4095812a05e4024832d023a229c40a84650c3a15d413685c1187211b404f417788ca352208ec73b012a05e46bf84cd0862211c45388b507a622ec135811d0f7902560248269012a05dc4234187886e188a0a4c3e7029105f6572835715b105b62708ad0823b03543f7836b0502036c08e816301ba0204296810700a205b40bac2630a4505b655784e1084903a606e8b7101d22ad20acc4f304061b043844157820a216206dc10502da055c26684d119b604144808105120e05640078105130213dc38388f508de036c3f984b9119a0acc2db847482db055c266816d04ea216422c84cd104209ac13184af193622920b6c4cd10b2055c00784cd130213444838cdb095213dc38388f508de036c466816d1162185c213842f0fd6230a0b6c4cd09a2241c1f3826904c21f2c20588a481b711bc06d85b70f69056e08288da82af04140ab415987c60f9c4c54157899a2164266815709da242a0abc4cd09a2241c66d81571a8e15d441083cd0b82027a0abc15902ae133413588e912161f2c1a2871882b3133446d4157899a08fa0a3c195095903b6076814682ab118c1ea4029946600a40f68a7082a3115c0c883530d05052626583f081bf037c423413783460a4a099c441099e2d5a098c42b0a3d04be61284a50e5501ce0198b630801000e00180728113000c044400180060002096c0030a1904ae1e1812e824f067c17940ef82aa055c64e40ed89c2136a061c1991ac607a2060c0c111de031406140d381da198c06940ed8f4a2eda071c1630fe1034e51184e1144d030e47b84cd1afe2d5c220874311ee023416f84d30186213a062c84f0e86031406088ee818b23dc006808d05be004c26980c385be234447888df01aa10fc02982d1018613845678cdd142d030e5138cdd15bd030646880c10186126c47b40c38182089c47b80c1011a10d423088571aea3002060c0c50182234425b8461011a10d415c83f50b661524061881108d21c92061c08d001a0dac25b82930e85030606284b708c2023421a893310c60ae4060826501850316427808d11a2068c133875707120a4a061c6df1221030636587d2817300346bf40a9862a2272046c8f7011a029e08288f4813f10c4210409d820a222a046c84f1172133404682810936027c04e8966813f126c04f8281099a0f4c0538d1312fd029e26682810139027e14084cd09361e3c04ec44716ad023645c8743011a36141ca813103fa24ec499893901aa084a046c8ed11be) (ReplayFast.packedGroup 6 0x264c01989910b92144c1288179006e00e406f40378b7e021466b80370122110c0dd86f6816709843b0408b80661e7c2768263011602cc25e826701de064c66085c90b0a144c3e48227022604140bc843100de020c51b80f902620af20c9c0b3097a13b4046830f0f6a17242db8513058601bc05987c9044e04140bc878304d6067402d82f90105064615981d2831f11bc037411b81b6140408d8c56831711643cf4189888601ba0b6c16d02e5032607480d7019105b60b6809a80ef0ecc035403980ee00e2091ca771666048c568417d833e01ca0a5c08d08da052c0b183cd00de337c6bb83b304da1e7c1878237032e09040eb85550c1a010a0a5c08d063e11b425e82530f3e0c3c237806f09a2337c6bb81b1029609b4116876107222e940eb80a881871344037409f81860ecc19083d0809b326c04f80cb009a33620bbc01302ed05ee07180e10b4a022a0bcc015091905de4e68d3282eb114404d407780e601dc073416d80fa035c025416384d20c620aec73305b6304450e8bcb00a616620a5c33902950566058819f015d03ce58680f31689010616f804080930ba4024415185de0122029c0530091053e170804882970e7418d406b875e01aa0a3c3b100d504f61608d0d06050416082890081bf041406f402b820a00aa032c10500c902660828098804304140104139820a07ea09bc105112904d608286028267041433b4131820a19fa097c1050bb504ae08285a082430414346411f820a283208dc1050bd504660828d46822f041431b4111820a192a083c10512c903e6082892081eb04144bb40f1820a2212077c105122503b6082894081d304144ab40e7820a2332071c105105d0386082887081a7041449740d1820a1b32064c1050fbd030e0828802818304143d340b9820a2192059c10510c102c6082887a815f041441940ab820a20ea054c1051051029e0828928814304144be409d820a243a04dc10512e9022e0828918810f04144524083820a247203fc1050d5901f6082889680e704144104069820a1f5202dc1050f99012e08288088087041441c403f820a204a01ec1050f6d00ee08287f6807304143e54035820a1fb2019c10512bd00a606a8c9a802f041400b4027820a210c2388844803b041438b890e803704440354019843e039a00ac43f0091004e15a8048801f0e54006400b84d618c2002c0b9072a0124002800f01da004c00780b9007a0e5400e8c770036002c1578015099a069c227841d0af230e200ac0b9007a0e5463b800b003631f4009800f003a1384220841b03561bda009c00f000a00f405c8395009203b4009801518ed004e106803d078a0f0c05080ab001e001405c83d9072a012400e80ed18fa31dc00d8019001632fc013813b0026021c0d3817a802702e401e8395000a003c02480ed18ee32fc63e803f003a13842208ad1035200ca007c03d07860f1405c839500b6003c106867c801f02e41ca802f003a003c27085d90026017c02e8029012200240f14033813603a2009c0b9001e138405c8395005e00f41ec801d00ba33745688007006a1a12007c0b9072a00bc002803f007a0f641e18049003a003c01980390026017466e80070016009c18b813b023e1a1416e87a2807302e41ca86148027004c01c82e317622dd40f98a7880732eec5bd81f31501004e53d8bb303e62dda002c0b9072a004c017801d007e004c04180910009004e009803f01720e542b78c2f007a0f6401ac0270275001605c803f072a0b1c5de8005007a0f641e183c5003a13340508035045a02cc01c80e10266069c393809d031d00d61348013817200f41ca803f185e03c42b782c705ee0f6400e800f0076024401a80430a561774009404399ae14ac1c340358122335c163856f0592320c01a80b3045a004e2668013036e030c0398b1c807702e41ca803f000a00f41e183c5014202e401e83d9007e0e5400e8c2f001e0bdc10884cd01e22ef4106803b090a09dc130829d0e4e13841548c83089d00ee163856f009213342878147007612c4061403f803a00fc048804b00d21b94021404b809601a605c839500920ca41978c23005e03b2025c4cd01720e541348265008600e409c813500960aa4165404b807e024405c8069007a00741ec821105ee083400784cd0fde143c0a3804b048e054437b404b8192062a021c03d001e010a01fc069007a0f0c1e2800f014201f401f804b0172138400e81a901ba2dcc04d8ad0809700fc05c80dd007a0f0c1ca8049003a06a4025808705ee01fc0be408783520374054807f8c1e026c21d8b7a8097003c295805d063a0ca201dc0dd00d613bc0be803b0cda1a1439284fd085e05dc253403f807e012c58e82c5003a003c266807f0fca06dc1e08073889e08f4147822c809702e401e82f701ba0f641ca800f099a11041fc83f70fde01cc0db80c2807f02e401e8395009200741978d090b7e31f4076403d817213341ca801d010e00fc39a803d07ba012c5ab8247089605b45b982650135012e04380b9072a00fc16383dd00d2133428287e10522012a01fc4cd0a0a0a3400780b9099a00fc0a380870a5600745ab8247045a1eb201fc0b9072a00fa043c0b9072a01242668087011603b401f874a8117017c019809302f6022a043c0b9010e0e5402480a709c2105c26d8d8107b9029e05c8087099a))) (q (q (ReplayFast.packedGroup 6 0x167408a401786321efc3d487bb0f8a06cc3e04013844e1d72001c8e511f60ee4484400182ae000413380030316004c04d80a1003a01d2009c4eb0002058c0c5817d0e350006009818b0f3e13b400080b1007a0084078400180061e7c00b8001002613b403480b9024212ec0c584f50abe05cc21680a904c603ba000c18b0026005c00c815709761e7c27684f50ad6157c10c85ef0046009c2388000804f10b40534001897613b427a855f01ae09142e485bb0a7e009c138827300fe14a41e480cd0472145c251802d074a0a8416a80010a6a152c0a98499191a043c2e940278976093424c852880471e7c025805b00ca09c41a8877d09f613fc084830b00ed00663cf84ed0026098c00c8471004e05b403e4019802e12ec3cf8263043217040c587610915005e00b879f09da004c04d88a901d204bc00c8263015e05d40828cdb0c2e109c1828014802f1e7c00b88a909da026c097801904c602bc1128013006a336c0ac81fe803322a40c58083023e089c0a0865e802f1e7c00c80170316004c02d84ed01f200860118074802f00843cf809d08e2098c0c5807309da005a010c0190f3e062c00984ed01de01a413180a900c2154c09380b88033062c009809d09761c14619801900d210b405c40198316197a009c2650025005e11280548027004c00b826b0151005e04385f502ad004e0ab84bd0316021c27885c90aa21e7c135807303ae067c5fd4003802e004c00c8261011a000c06d80f90042041a00cc0170256004c04684ef000601d400c8263007622ac021811903e9006600b812b00260234001807501b6006407c808d0043039401d4019810622a41bb8034802f000c03a8017020d004e00180750026006400bc265002e00a407c4019800603d403a801301aa0e1400c826101ba05fc01083991559006600180f900ea004c014811904ce00aa009c1070007056c001807501aa02043cf400380ea0dac11f81e506e60f840af8013000611241f0846108ca041405786d30279004e04684ef097a004c64d808304c605cc0574013811a13bc0b1812b115209ac27a8d2b015d000e0ab815b000600cc01b84f1079e00e4009823719b615d42cf80db06da0d1417e809f0a0a09b43cf801903360302009c269002500e600980370066041c078823709e214a4134803a8033099c009c0e70032000c01b8033079e13c466d85150b1e00fc00981070e1e150c0358320802700dc2788cdb0066144461981571842067400c80130b9216ec2bd8038807f00dc2788cdb0066144461981571842067400c80130b9216ec2bd88a900731e7c0e9830f05660aec16181890209006601b8157002600cc278800319b614542888581186600644548c21033a22ac38e836d0d6604141598038803300dc01984f10006336c27a8573007e00640868034803300fc01b8157046e13c466d8033000613d42b985150ac2144461985c90af6018c02685ed03aa019c0b3816b02c2045c6128c2100321bc430e80d9019e02dc0ce8185043a04d429985370a6a081c096854b011201c40ef83110649019e019803709e2336c155804d807e000c0ab803709e2336c01983cf0a2230cc0268097085a0c82031c033006e13c40ab8003007e336c1e784f50a7e14542b08259009a025c0948320809b09b401b803309e2000c1e78cdb0bc6168c2e4851301b6059c141809f00c500fe0018157006e00cc2788cdb0bc6168c28a85610b92144c06d803f07660f440aa815f00d6019c026406b806600dc2788cdb0006172428980db04d61f3c057403f8066000c01b8157046e13c466d84f50ae61724289857b01b63094065803f021201ac185832500e204ec0af8797050d00fe01b84f119b600cc00181570a2a15842e4851301b600fa033c109007f1e5c12c401382ae00dc66d803300060f3c27b879f007e004c1c684f11152336c063803500ce09ac057406789e2336c2888c33184207ac0ac401389e214542b085110b0217242bd8177139a004c04b85c704f20d742be83270d6629740a180a307660364185830d077a0d0c2cd81470a3a042412e8078807f13c466d80d3002a32e201cc4430f3e052403740038006099c00180390f3e00fc08284d9006e019c046830f09e21ed430f858f08da046a033c037030e038201fc037006609ac01f80e10192326a01fc26b011a00dc3cf8033007e01bc66d815707d213c42e487770af60644200403f811a0c3c01b84f1006611bc16185bb165a172401e8493096500e601b803310a20e0c0ce8039084e00fc0828a07026500fe4288067006d00e64288033006e0e0c27880ed0f3e1f240ce8b2d0a2613c4082822702f202543c1818e800700dc1298003027200dc019803f0072026464d4039807e02343cf803703ae12f42788033165a18642dc872909ea15442dd856d04da157c01c8c0908aa0344069831304de06bc63281a500f500fe05c808d0f3e0384187803704a604dc01f84f119b62adc30e826d0071000e3cf8037000621442d280aa807311b423780c30a05000e01b879f0066023400181d700720384134803d0216149201cc03703ae058c0468253185a065c2ad826d0b761b3c0378d7708da30240bd400382c6023401b8033007e038c088814b185a0c3c2ad8555000616ec2c780c1074a128416983b3162500de045808704c20994059822d0492) (ReplayFast.packedGroup 5 0x1d6c5ea83cb0812000c5e84009801e098c0044015801a001c3cd820f0f322ebc239848917a9004e00087650015003e599800f00020034003800b163a306c0098023060207ac50c8025000a2d1405280410a3214740088baf041a31d40278a76802300040058c1b163a0c0450c84451a76072c393818d16e50016000800d0016306c58e83011432111400289df03022ebc69d81cb19762dca007c00d000e19a413e400b80162f3c008800f1785004600880150a5e286200ac01100162f3c0a88c3f17810046000800b182d003e024814f14322d8c5e0400b872e001c00540098026001e00380111431001e0048b45000e2f3c07d8101161a015c56840078002001c00780090a560c0458e801501e62b440188495197e03740c180bd0126312c173801900350056006800f0a8a00245a28057017e2b4409d8123002e05a40b840078012001a007c0010012003c1ca800799ba017402f8ad1000e023c07580f28013000400680ad0b9609fc6c08c7103062b445868b73001203dc5e783950602277c5e981b503862e2a008c00d00a200745a2801113be060400a8bae802300440a68600803b014407f829918a22b4200ac0511a76072c6268b7280230004007839519ba009a007cbcf001e2b446288b0d01f603f450c85cb1689003e080810301ee2d1450c827f1619002e0068001000a1c94009801115a2002c27384e9099e00545d7800f088e083c0d18b730b8634ec63883e0802b0004006800509122f543a784730e91004e006868905e9004613580dc801700041ca800f175e198c005400f801a0f3c00982230d12003c0178d8100ba017c53b8b45000e007c047812502de03ac09f8b0c801f28640e5800d0e4a098c1358737050a129a005c00d001608b43ad826b00021c940ae841f0e42183a005c00d0026003c005822c801f00045d784e1002a2eea006c2690052003c0068011118d00360008029001e234c23180dd00560074006836b06321efc4c68046801f000400780150002058c006802109c209a406e8ae4805700a439f40118002003401084e1002100a6134801d005200ac27687128057000424f849d003a3344006402982c600a4232845904ce207a008c697002100a6000800d023a0072013c0531431008e000836b05f61632010c26901ba058c568401d84d2215c426884b0f5200042768725001a0dac22c806c803320b4062401780b22142008c001001a0a2c14a826104ce0a5c1cb80dd002e0c6400c80110e6e05943d94019863210e406e822f0032007435d81d1039a26ca00ec5c30352115c0c68145146d006611780bb159a26dc5648ac5039e09545598a9908ae)) (q (ReplayFast.packedGroup 2 0x73c0e18baf143212fc5c5400380260004004800b000e000c58e82bf1836097c2ef81a900460c045e180bf18b6001414f8a1900222c345688b45004a2ebc10b80b5014a08045c58041008a2eaa001c003033a00040058bd3088e00544cb846108b5000e000800d0016109c60e85c31716071c5d7848918c2) (q (ReplayFast.packedGroup 1 0x91a000c001001a001c4cb89950016000c5b98005084e111422387250346083c00a8baf1836083417d8c750f160cbc198400597a600340018b73039a) (ReplayFast.packedGroup 0 0x1001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16801 : (runProg 6 (evenMask 217) (s16801,get4 s16801 0) p16801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h56 h64 h76 h84 h90 h91 h94 h104 h106 h107 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s16801 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5035,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,Z6811,Z1103,Z1103⟩,(R (R Z2611 u118 118) u122 122),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z295,(R (R Z5383 u90 90) u107 107),Z295,Z295⟩,⟨Z1606,(R (R Z7029 u40 40) u104 104),Z1606,Z1606⟩,(R Z2876 u120 120),(R (R (R Z4335 u27 27) u91 91) u107 107)⟩,⟨⟨Z559,(R (R Z5497 u27 27) u91 91),Z559,Z559⟩,⟨Z1864,Z7216,Z1864,Z1864⟩,(R (R Z3258 u125 125) u128 128),(R Z4734 u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5833 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2253,(R Z7578 u28 28),Z2253,Z2253⟩,Z3710,(R (R (R Z4864 u76 76) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5220 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1193 20),(R (R Z6864 u40 40) u104 104),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2661,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z333 71),(R (R Z5425 u27 27) u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1666 1),Z7068,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2945 57),(R Z4383 u106 106)⟩,⟨⟨Z654,(R Z5557 u107 107),Z654,Z654⟩,⟨Z1931,Z7287,Z1931,Z1931⟩,Z3384,(R Z4778 u76 76)⟩,⟨⟨(R u20 Z877 20),Z6718,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z2316 u46 46),Z7632,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3760,(R (R Z4922 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6906,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2694,Z4199⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5450 u27 27) u91 91) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1750,Z7103,Z1750,Z1750⟩,(R u57 Z3019 57),Z4462⟩,⟨⟨(R u7 Z713 7),Z5636,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2023 71),Z7440,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3470,(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107)⟩,⟨⟨(R u20 Z973 20),Z6749,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2431,(R (R (R Z7743 u28 28) u40 40) u104 104),Z2431,Z2431⟩,Z3827,(R (R (R Z4957 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5338 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6955,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u62 (R u56 Z2783 56) 62),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5474 u27 27) u91 91) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1820,(R (R Z7158 u40 40) u104 104),Z1820,Z1820⟩,Z3117,(R Z4587 u106 106)⟩,⟨⟨Z768,(R (R Z5754 u106 106) u107 107),Z768,Z768⟩,⟨Z2198,(R Z7502 u28 28),Z2198,Z2198⟩,Z3589,(R (R Z4839 u76 76) u106 106)⟩,⟨⟨Z1070,Z6786,Z1070,Z1070⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z7810 u40 40) u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3875,(R (R Z5012 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),Z6817,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2620,(R Z3995 u76 76)⟩,⟨⟨(R u7 Z317 7),(R Z5390 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7042,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u56 Z2900 56) u64 64),(R (R Z4342 u27 27) u91 91)⟩,⟨⟨Z599,(R (R Z5502 u27 27) u91 91),Z599,Z599⟩,⟨(R Z1870 u104 104),(R (R Z7243 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z3263 u125 125),(R Z4740 u76 76)⟩,⟨⟨(R u1 Z825 1),Z5856,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2257,Z7586,Z2257,Z2257⟩,Z3718,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5245,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1222,(R (R Z6874 u40 40) u104 104),Z1222,Z1222⟩,(R u56 Z2667 56),Z4071⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1694 65),Z7075,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2955 121),Z4391⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5586,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z7297 u28 28),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3425,(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6727,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2336,Z7641,Z2336,Z2336⟩,Z3775,(R (R (R Z4937 u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5316 u27 27) u90 90) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6922 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R (R Z2714 u84 84) u120 120),Z4227⟩,⟨⟨Z436,(R (R Z5459 u27 27) u91 91),Z436,Z436⟩,⟨(R Z1760 u106 106),Z7119,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 Z3030 57),Z4486⟩,⟨⟨(R u7 Z722 7),(R (R Z5668 u106 106) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2095 57),(R (R Z7469 u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3515,(R (R (R Z4808 u27 27) u76 76) u91 91)⟩,⟨⟨(R u20 Z980 20),(R Z6754 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2449 u107 107),(R Z7752 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3833,(R (R (R Z4962 u27 27) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5354 u90 90) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z6972 u28 28),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R u62 Z2790 62),(R Z4310 u90 90)⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5479 u27 27) u91 91) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1827,Z7168,Z1827,Z1827⟩,(R (R Z3123 u122 122) u128 128),(R Z4614 u107 107)⟩,⟨⟨Z777,(R Z5766 u106 106),Z777,Z777⟩,⟨Z2212,Z7515,Z2212,Z2212⟩,Z3595,(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R Z1075 u117 117),Z6793,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2535 121),Z7827,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3879,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5200 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),Z6833,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2640,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u71 Z321 71),(R Z5402 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1638,Z7050,Z1638,Z1638⟩,(R u57 Z2935 57),(R (R Z4351 u27 27) u91 91)⟩,⟨⟨Z632,Z5513,Z632,Z632⟩,⟨Z1883,(R Z7254 u28 28),Z1883,Z1883⟩,Z3325,(R Z4746 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6493 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2261,(R (R Z7613 u40 40) u104 104),Z2261,Z2261⟩,Z3735,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5269 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6883,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u56 (R u20 Z2673 20) 56),(R Z4086 u107 107)⟩,⟨⟨(R u71 Z368 71),(R (R Z5441 u27 27) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1701 65),Z7082,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2962 121),Z4422⟩,⟨⟨Z679,(R (R Z5608 u106 106) u107 107),Z679,Z679⟩,⟨(R u7 Z1990 7),(R (R Z7338 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6733,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R (R Z7707 u40 40) u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3782,(R Z4944 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5320 u27 27) u90 90) u91 91),Z141,Z141⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6928,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2740,(R (R (R Z4255 u27 27) u90 90) u91 91)⟩,⟨⟨Z452,(R (R (R Z5465 u27 27) u91 91) u106 106),Z452,Z452⟩,⟨Z1773,(R (R (R Z7132 u28 28) u40 40) u104 104),Z1773,Z1773⟩,(R u121 Z3055 121),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z5678 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u121 Z2128 121),Z7483,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3531,(R Z4819 u76 76)⟩,⟨⟨(R u20 Z989 20),Z6761,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z7760 u28 28) u40 40) u104 104),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3860,(R Z4981 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5371 u90 90),Z247,Z247⟩,⟨Z1557,(R Z6982 u28 28),Z1557,Z1557⟩,(R u56 Z2827 56),(R (R Z4316 u27 27) u91 91)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5483 u27 27) u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1834,(R (R Z7197 u40 40) u104 104),Z1834,Z1834⟩,(R u62 (R u57 Z3131 57) 62),Z4646⟩,⟨⟨Z788,(R Z5782 u106 106),Z788,Z788⟩,⟨Z2245,(R Z7523 u28 28),Z2245,Z2245⟩,Z3618,(R Z4852 u76 76)⟩,⟨⟨Z1082,Z6798,Z1082,Z1082⟩,⟨Z2581,(R (R Z7844 u40 40) u104 104),Z2581,Z2581⟩,Z3883,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5214 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2646,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z329 71),(R (R Z5419 u27 27) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1646 94),Z7057,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u57 Z2941 57),(R (R Z4363 u27 27) u91 91)⟩,⟨⟨Z649,Z5540,Z649,Z649⟩,⟨(R Z1920 u117 117),Z7276,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3352,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u65 Z854 65),Z6713,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z7625 u40 40) u104 104),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3741,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5283 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1244 57),(R (R Z6896 u40 40) u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u20 Z2681 20),Z4115⟩,⟨⟨(R u1 Z398 1),(R (R Z5446 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1726,Z7091,Z1726,Z1726⟩,(R u62 (R u57 Z2970 57) 62),(R Z4435 u107 107)⟩,⟨⟨(R u94 Z695 94),Z5626,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u71 Z2018 71),Z7412,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3451,(R (R (R Z4800 u27 27) u76 76) u91 91)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z6738 u28 28),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2407,(R (R Z7723 u40 40) u104 104),Z2407,Z2407⟩,Z3805,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5325 u27 27) u90 90) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1470 u30 30),(R Z6936 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z460,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z460,Z460⟩,⟨(R Z1815 u107 107),(R (R Z7153 u40 40) u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5720 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2159 u46 46),(R (R Z7496 u40 40) u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3566,(R Z4832 u76 76)⟩,⟨⟨Z1038,Z6779,Z1038,Z1038⟩,⟨Z2487,(R Z7765 u28 28),Z2487,Z2487⟩,Z3866,(R Z4993 u107 107)⟩⟩,⟨⟨⟨Z268,(R (R Z5377 u90 90) u106 106),Z268,Z268⟩,⟨Z1589,(R (R Z7011 u40 40) u104 104),Z1589,Z1589⟩,(R (R Z2872 u117 117) u120 120),(R (R (R Z4330 u27 27) u91 91) u106 106)⟩,⟨⟨Z551,(R (R Z5488 u27 27) u91 91),Z551,Z551⟩,⟨Z1852,Z7203,Z1852,Z1852⟩,(R Z3232 u64 64),Z4671⟩,⟨⟨Z804,(R Z5802 u107 107),Z804,Z804⟩,⟨Z2249,(R (R Z7557 u40 40) u104 104),Z2249,Z2249⟩,Z3653,(R (R Z4860 u76 76) u106 106)⟩,⟨⟨(R Z1097 u30 30),Z6804,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2602,Z7852,Z2602,Z2602⟩,(R Z3974 u76 76),Z5029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5040,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z6813 u40 40) u104 104),Z1114,Z1114⟩,(R (R Z2612 u118 118) u122 122),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z296,(R (R Z5384 u90 90) u107 107),Z296,Z296⟩,⟨Z1614,Z7038,Z1614,Z1614⟩,(R u56 Z2885 56),(R (R (R Z4336 u27 27) u91 91) u107 107)⟩,⟨⟨Z561,(R (R Z5498 u27 27) u91 91),Z561,Z561⟩,⟨(R Z1866 u104 104),(R (R Z7222 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4736 u27 27) u76 76) u91 91)⟩,⟨⟨(R Z810 u76 76),Z5838,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2254,Z7581,Z2254,Z2254⟩,Z3712,(R (R Z4866 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5231 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6865,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2663,(R Z4060 u90 90)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1672 1),Z7069,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2946 57),(R Z4386 u107 107)⟩,⟨⟨Z657,Z5570,Z657,Z657⟩,⟨(R (R Z1945 u40 40) u46 46),Z7288,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3386,(R Z4782 u76 76)⟩,⟨⟨(R u20 Z879 20),Z6719,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2318 u46 46),(R Z7633 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3762,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5308 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1312 u28 28),Z6918,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2695,Z4206⟩,⟨⟨(R u65 Z428 65),(R (R Z5452 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1754,Z7105,Z1754,Z1754⟩,(R u57 Z3020 57),Z4463⟩,⟨⟨(R u7 Z714 7),(R (R Z5663 u106 106) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2083,Z7442,Z2083,Z2083⟩,Z3471,(R (R (R Z4805 u27 27) u76 76) u91 91)⟩,⟨⟨(R u20 Z974 20),Z6750,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2435,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2435,Z2435⟩,Z3828,(R (R Z4958 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5344 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6957,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4294 u90 90)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z5475 u27 27) u91 91) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1821,(R (R Z7163 u40 40) u104 104),Z1821,Z1821⟩,(R (R Z3118 u122 122) u128 128),(R Z4590 u107 107)⟩,⟨⟨Z770,(R (R (R Z5757 u106 106) u107 107) u117 117),Z770,Z770⟩,⟨Z2204,Z7508,Z2204,Z2204⟩,Z3591,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R Z1072 u117 117),(R (R Z6788 u40 40) u104 104),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2509 57),(R (R Z7823 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3876,(R Z5013 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),Z6818,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2623,(R Z3999 u76 76)⟩,⟨⟨(R u71 Z318 71),(R Z5395 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1633 94),(R Z7043 u28 28),(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z4343 u27 27) u91 91)⟩,⟨⟨Z609,(R (R (R Z5504 u27 27) u91 91) u117 117),Z609,Z609⟩,⟨Z1871,Z7244,Z1871,Z1871⟩,Z3319,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u1 Z827 1),(R Z5858 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2258,(R (R (R Z7592 u28 28) u40 40) u104 104),Z2258,Z2258⟩,Z3719,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5249 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1229 u84 84),(R (R Z6876 u40 40) u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u20 Z2670 20),(R Z4082 u106 106)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1695 65),(R (R Z7077 u40 40) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2956 121),(R Z4407 u117 117)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5589 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7302 u40 40) u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3427,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R Z913 u84 84),Z6729,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z7647 u28 28) u40 40) u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3776,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z6925,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,(R (R Z2715 u84 84) u120 120),Z4245⟩,⟨⟨Z440,(R (R (R Z5460 u27 27) u91 91) u117 117),Z440,Z440⟩,⟨(R Z1762 u106 106),Z7124,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z3032 57),Z4494⟩,⟨⟨(R u71 Z733 71),(R Z5670 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u57 Z2100 57),Z7470,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3524,(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117)⟩,⟨⟨(R u20 Z982 20),Z6757,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2452 u107 107),(R Z7753 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3854,(R (R Z4964 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5358 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6976,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u62 Z2792 62),(R Z4311 u90 90)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5480 u27 27) u91 91) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1828,Z7189,Z1828,Z1828⟩,(R u62 (R u57 Z3125 57) 62),(R Z4618 u107 107)⟩,⟨⟨Z778,(R Z5772 u106 106),Z778,Z778⟩,⟨Z2242,Z7516,Z2242,Z2242⟩,Z3596,(R Z4847 u76 76)⟩,⟨⟨Z1076,Z6794,Z1076,Z1076⟩,⟨(R u121 Z2541 121),Z7830,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3880,(R (R Z5017 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5206 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1169 71),Z6835,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2643,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u71 Z322 71),(R Z5406 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1640,Z7051,Z1640,Z1640⟩,(R u57 Z2936 57),(R (R (R Z4354 u27 27) u91 91) u117 117)⟩,⟨⟨Z635,Z5519,Z635,Z635⟩,⟨Z1885,(R (R Z7267 u40 40) u104 104),Z1885,Z1885⟩,Z3335,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z6495 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2262,Z7615,Z2262,Z2262⟩,Z3737,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5275 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6887,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u56 Z2677 56),Z4095⟩,⟨⟨(R Z386 u104 104),(R (R Z5443 u27 27) u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1712,Z7084,Z1712,Z1712⟩,(R u121 Z2963 121),(R Z4430 u106 106)⟩,⟨⟨(R u94 Z681 94),(R Z5609 u106 106),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u7 Z1996 7),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3445,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R Z943 u27 27),Z6734,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2401,(R (R Z7713 u40 40) u104 104),Z2401,Z2401⟩,Z3783,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z5321 u27 27) u90 90) u91 91),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1447,Z6931,Z1447,Z1447⟩,Z2741,(R (R (R Z4256 u27 27) u90 90) u91 91)⟩,⟨⟨Z453,(R (R (R Z5466 u27 27) u91 91) u106 106),Z453,Z453⟩,⟨Z1787,(R Z7133 u28 28),Z1787,Z1787⟩,Z3071,(R Z4562 u106 106)⟩,⟨⟨(R u71 Z742 71),Z5685,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7490,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3534,(R Z4826 u76 76)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6762,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z7761 u28 28) u40 40) u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3861,Z4983⟩⟩,⟨⟨⟨Z262,(R (R (R Z5373 u90 90) u106 106) u107 107),Z262,Z262⟩,⟨Z1562,Z6988,Z1562,Z1562⟩,(R u56 Z2830 56),(R (R Z4318 u27 27) u91 91)⟩,⟨⟨Z547,(R (R (R Z5484 u27 27) u91 91) u117 117),Z547,Z547⟩,⟨Z1838,Z7198,Z1838,Z1838⟩,(R u62 Z3181 62),Z4666⟩,⟨⟨Z794,(R (R Z5785 u106 106) u117 117),Z794,Z794⟩,⟨Z2246,(R (R (R Z7526 u28 28) u40 40) u104 104),Z2246,Z2246⟩,Z3619,(R Z4853 u76 76)⟩,⟨⟨Z1088,Z6800,Z1088,Z1088⟩,⟨Z2582,(R (R Z7845 u40 40) u104 104),Z2582,Z2582⟩,Z3884,(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5216 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),(R Z6844 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2649,(R Z4042 u76 76)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1649,(R Z7058 u28 28),Z1649,Z1649⟩,(R u57 Z2942 57),(R (R Z4366 u27 27) u91 91)⟩,⟨⟨Z651,(R Z5543 u106 106),Z651,Z651⟩,⟨(R Z1921 u117 117),(R (R Z7283 u40 40) u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3372,(R Z4771 u76 76)⟩,⟨⟨(R u65 Z856 65),Z6715,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7627,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3752,(R Z4893 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1245 57),Z6897,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u20 Z2682 20),Z4119⟩,⟨⟨(R u65 Z415 65),(R (R Z5447 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,Z7093,Z1729,Z1729⟩,(R u62 (R u57 Z2971 57) 62),Z4442⟩,⟨⟨(R Z700 u110 110),Z5627,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u71 Z2019 71),Z7416,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3454,(R (R (R Z4801 u27 27) u76 76) u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z6743 u40 40) u104 104),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2413,(R (R Z7725 u40 40) u104 104),Z2413,Z2413⟩,Z3806,(R (R Z4952 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5326 u27 27) u90 90) u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1471 u30 30),(R (R Z6941 u40 40) u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 Z2777 62),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5471 u27 27) u91 91) u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1816 u107 107),Z7154,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z3097 u28 28) u64 64),(R Z4582 u106 106)⟩,⟨⟨(R u71 Z749 71),Z5732,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2161 u46 46),Z7497,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3568,(R Z4836 u76 76)⟩,⟨⟨Z1041,Z6780,Z1041,Z1041⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7768 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3868,(R Z5002 u106 106)⟩⟩,⟨⟨⟨Z269,(R (R Z5380 u90 90) u106 106),Z269,Z269⟩,⟨(R Z1600 u91 91),(R (R Z7017 u40 40) u104 104),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R Z2873 u117 117) u120 120),(R (R (R Z4331 u27 27) u91 91) u106 106)⟩,⟨⟨Z553,(R (R Z5489 u27 27) u91 91),Z553,Z553⟩,⟨Z1858,Z7204,Z1858,Z1858⟩,(R Z3233 u64 64),(R Z4715 u117 117)⟩,⟨⟨(R Z805 u76 76),(R (R Z5813 u107 107) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z2250,(R (R Z7559 u40 40) u104 104),Z2250,Z2250⟩,Z3675,(R (R Z4861 u76 76) u106 106)⟩,⟨⟨(R Z1098 u30 30),Z6805,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2607 u118 118) u122 122),(R Z3975 u76 76),Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5041,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1119 94),Z6814,(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2613,(R (R (R Z3990 u27 27) u76 76) u91 91)⟩,⟨⟨Z297,(R (R Z5388 u90 90) u107 107),Z297,Z297⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7039,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 Z2891 56),(R (R Z4338 u27 27) u91 91)⟩,⟨⟨Z564,(R (R (R Z5499 u27 27) u91 91) u117 117),Z564,Z564⟩,⟨(R Z1867 u104 104),Z7223,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z3260 u125 125) u128 128),(R Z4738 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5845,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2255,(R (R Z7583 u40 40) u104 104),Z2255,Z2255⟩,Z3713,(R (R Z4867 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5239,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 Z1197 56),Z6866,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2664,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨(R u7 Z339 7),(R (R Z5429 u27 27) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1689 65),Z7071,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2947 57),(R Z4387 u107 107)⟩,⟨⟨Z663,Z5572,Z663,Z663⟩,⟨(R (R Z1948 u40 40) u46 46),Z7293,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z3422,(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91)⟩,⟨⟨Z881,Z6720,Z881,Z881⟩,⟨(R Z2319 u46 46),Z7637,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3763,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5312,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6919,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2700,(R Z4215 u106 106)⟩,⟨⟨(R u65 Z430 65),(R (R Z5453 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1757,Z7107,Z1757,Z1757⟩,(R u57 Z3021 57),Z4467⟩,⟨⟨(R u7 Z716 7),(R Z5665 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3503,(R (R (R Z4806 u27 27) u76 76) u91 91)⟩,⟨⟨(R u20 Z976 20),Z6751,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2437,(R Z7750 u28 28),Z2437,Z2437⟩,Z3829,(R (R Z4959 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5350 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6960,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u62 (R u56 Z2787 56) 62),(R Z4306 u90 90)⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5476 u27 27) u91 91) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1822,(R (R Z7165 u40 40) u104 104),Z1822,Z1822⟩,(R (R Z3119 u122 122) u128 128),(R Z4594 u107 107)⟩,⟨⟨Z771,(R (R Z5759 u106 106) u107 107),Z771,Z771⟩,⟨Z2207,Z7510,Z2207,Z2207⟩,Z3593,(R Z4842 u76 76)⟩,⟨⟨(R Z1073 u117 117),Z6789,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2512 57),(R (R Z7824 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3877,(R Z5014 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5198 u90 90) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R Z6829 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2632,(R Z4002 u76 76)⟩,⟨⟨(R u71 Z319 71),(R Z5396 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 Z1635 94),(R (R Z7048 u40 40) u104 104),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z4346 u27 27) u91 91)⟩,⟨⟨Z621,(R (R (R Z5505 u27 27) u91 91) u117 117),Z621,Z621⟩,⟨Z1874,(R (R (R Z7252 u28 28) u40 40) u104 104),Z1874,Z1874⟩,Z3321,(R Z4743 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z6151 u40 40) u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2259,(R Z7596 u28 28),Z2259,Z2259⟩,Z3722,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5264 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6878,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u56 Z2671 56),(R Z4083 u106 106)⟩,⟨⟨(R u71 Z365 71),(R (R Z5435 u27 27) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1698 65),Z7078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2957 121),Z4413⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5592,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7303,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3433,(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6731,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7690 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3778,(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z6926,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R (R Z2717 u84 84) u120 120),Z4251⟩,⟨⟨Z446,(R (R Z5462 u27 27) u91 91),Z446,Z446⟩,⟨(R Z1763 u106 106),Z7126,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z3045 121),Z4545⟩,⟨⟨(R u71 Z736 71),(R Z5673 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u57 Z2102 57),(R (R Z7479 u40 40) u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3527,(R (R (R Z4811 u27 27) u76 76) u91 91)⟩,⟨⟨(R u20 Z983 20),(R (R Z6759 u40 40) u104 104),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2453 u107 107),(R (R (R Z7754 u28 28) u40 40) u104 104),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3858,Z4977⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5363 u90 90) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1553,Z6978,Z1553,Z1553⟩,Z2825,(R (R Z4314 u27 27) u91 91)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5481 u27 27) u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1832,Z7191,Z1832,Z1832⟩,(R u62 (R u57 Z3129 57) 62),(R Z4619 u107 107)⟩,⟨⟨Z779,(R Z5774 u106 106),Z779,Z779⟩,⟨Z2243,Z7518,Z2243,Z2243⟩,Z3615,(R (R Z4849 u76 76) u106 106)⟩,⟨⟨Z1077,Z6795,Z1077,Z1077⟩,⟨(R u121 Z2542 121),Z7831,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3881,(R Z5019 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5210 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1171 71),Z6837,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2644,(R Z4022 u76 76)⟩,⟨⟨(R u71 Z327 71),(R (R Z5413 u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1643 94),Z7054,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u57 Z2939 57),(R (R (R Z4356 u27 27) u91 91) u117 117)⟩,⟨⟨Z646,Z5526,Z646,Z646⟩,⟨Z1898,(R (R Z7273 u40 40) u104 104),Z1898,Z1898⟩,Z3337,(R Z4749 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z6549 u28 28) u40 40) u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2285,Z7616,Z2285,Z2285⟩,Z3738,(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5279 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,Z6888,Z1235,Z1235⟩,(R u56 Z2678 56),(R Z4107 u117 117)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1723,(R Z7085 u28 28),Z1723,Z1723⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4431 u106 106)⟩,⟨⟨(R u94 Z686 94),(R Z5615 u106 106),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u7 Z1997 7),Z7398,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3446,(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z6735,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2402,Z7714,Z2402,Z2402⟩,Z3787,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5322 u27 27) u90 90) u91 91),Z163,Z163⟩,⟨Z1461,Z6932,Z1461,Z1461⟩,Z2743,(R Z4259 u90 90)⟩,⟨⟨Z456,(R (R (R Z5467 u27 27) u91 91) u106 106),Z456,Z456⟩,⟨Z1790,(R (R Z7147 u40 40) u104 104),Z1790,Z1790⟩,(R Z3092 u64 64),(R Z4566 u106 106)⟩,⟨⟨(R u71 Z745 71),Z5691,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2151,(R Z7491 u28 28),Z2151,Z2151⟩,Z3563,(R (R Z4828 u76 76) u106 106)⟩,⟨⟨Z1023,Z6764,Z1023,Z1023⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z7762 u28 28) u40 40) u104 104),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3863,Z4989⟩⟩,⟨⟨⟨Z265,(R (R Z5374 u90 90) u106 106),Z265,Z265⟩,⟨Z1583,Z6990,Z1583,Z1583⟩,Z2868,(R (R Z4319 u27 27) u91 91)⟩,⟨⟨Z548,(R (R Z5486 u27 27) u91 91),Z548,Z548⟩,⟨(R Z1839 u40 40),Z7200,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4667⟩,⟨⟨Z799,(R Z5788 u106 106),Z799,Z799⟩,⟨Z2247,(R (R Z7541 u40 40) u104 104),Z2247,Z2247⟩,Z3620,(R Z4854 u76 76)⟩,⟨⟨Z1092,(R (R Z6801 u40 40) u104 104),Z1092,Z1092⟩,⟨Z2586,(R (R Z7846 u40 40) u104 104),Z2586,Z2586⟩,Z3885,(R Z5024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5217 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z6847 u28 28),Z1182,Z1182⟩,Z2658,(R Z4046 u76 76)⟩,⟨⟨(R u71 Z331 71),(R (R Z5423 u27 27) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1657 u128 128),(R (R Z7063 u40 40) u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2943 57),Z4371⟩,⟨⟨Z652,(R Z5549 u106 106),Z652,Z652⟩,⟨(R Z1923 u117 117),(R (R Z7284 u40 40) u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3373,(R (R Z4774 u76 76) u106 106)⟩,⟨⟨Z864,Z6716,Z864,Z864⟩,⟨Z2295,Z7630,Z2295,Z2295⟩,Z3756,(R Z4897 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5298,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6903,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u56 (R u20 Z2684 20) 56),(R Z4191 u90 90)⟩,⟨⟨(R u65 Z418 65),(R (R Z5448 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1741,Z7096,Z1741,Z1741⟩,(R u62 (R u57 Z2972 57) 62),Z4443⟩,⟨⟨(R u7 Z707 7),(R Z5628 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2021 71),Z7421,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3456,(R (R (R Z4802 u27 27) u76 76) u91 91)⟩,⟨⟨(R Z969 u91 91),Z6744,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2427,Z7727,Z2427,Z2427⟩,Z3809,(R (R Z4954 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5328 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1472 u30 30),Z6942,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 Z2780 62),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z5472 u27 27) u91 91) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1817 u107 107),Z7155,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3106,(R Z4583 u106 106)⟩,⟨⟨(R u71 Z751 71),Z5733,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2162 u46 46),Z7499,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3569,(R Z4837 u76 76)⟩,⟨⟨Z1044,Z6782,Z1044,Z1044⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z7798 u40 40) u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3873,Z5004⟩⟩,⟨⟨⟨Z288,(R (R Z5381 u90 90) u106 106),Z288,Z288⟩,⟨(R Z1601 u91 91),Z7020,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R (R Z2874 u117 117) u120 120),(R (R (R Z4332 u27 27) u91 91) u106 106)⟩,⟨⟨Z555,(R (R Z5494 u27 27) u91 91),Z555,Z555⟩,⟨Z1859,(R (R Z7210 u40 40) u104 104),Z1859,Z1859⟩,(R Z3234 u64 64),Z4730⟩,⟨⟨(R Z806 u76 76),(R Z5816 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2251,Z7561,Z2251,Z2251⟩,Z3677,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨(R Z1100 u30 30),Z6807,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R (R Z2608 u118 118) u122 122),(R Z3976 u76 76),Z5031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5052 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1125 u118 118),Z6816,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2619,(R (R (R Z3992 u27 27) u76 76) u91 91)⟩,⟨⟨Z298,(R (R Z5389 u90 90) u107 107),Z298,Z298⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7040,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z4339 u27 27) u91 91)⟩,⟨⟨(R Z572 u28 28),(R (R Z5501 u27 27) u91 91),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1869 u104 104),Z7227,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z3261 u125 125) u128 128),(R Z4739 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5848 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2256,Z7584,Z2256,Z2256⟩,Z3715,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5241,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6867,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,Z2666,(R (R Z4063 u27 27) u91 91)⟩,⟨⟨(R u71 Z361 71),(R (R Z5431 u27 27) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1692 65),(R Z7072 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2948 57),Z4390⟩,⟨⟨(R Z673 u30 30),Z5576,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1950 u40 40) u46 46),Z7294,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,Z3424,(R (R Z4787 u76 76) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6726 u40 40) u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2320 u46 46),Z7639,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3764,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5315 u27 27) u90 90) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6920,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2706,(R Z4219 u107 107)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1759 u106 106),(R (R Z7113 u40 40) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u57 Z3029 57),(R Z4478 u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5666 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2089 57),(R (R Z7456 u40 40) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3509,(R (R (R Z4807 u27 27) u76 76) u91 91)⟩,⟨⟨(R u20 Z977 20),Z6753,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2441,(R Z7751 u28 28),Z2441,Z2441⟩,Z3830,(R (R Z4961 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5353 u90 90) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6969,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u62 Z2789 62),(R Z4307 u90 90)⟩,⟨⟨Z515,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z515,Z515⟩,⟨Z1826,Z7167,Z1826,Z1826⟩,(R (R Z3120 u122 122) u128 128),(R Z4598 u107 107)⟩,⟨⟨Z774,(R Z5762 u106 106),Z774,Z774⟩,⟨Z2210,(R Z7512 u28 28),Z2210,Z2210⟩,Z3594,(R Z4843 u76 76)⟩,⟨⟨(R Z1074 u117 117),Z6791,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2518 57),(R (R Z7825 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3878,(R Z5015 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5199 u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),Z6832,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2635,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u71 Z320 71),(R Z5401 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1637,Z7049,Z1637,Z1637⟩,(R u57 Z2933 57),(R (R Z4350 u27 27) u91 91)⟩,⟨⟨Z625,(R (R Z5508 u27 27) u91 91),Z625,Z625⟩,⟨Z1879,(R Z7253 u28 28),Z1879,Z1879⟩,Z3323,(R Z4745 u76 76)⟩,⟨⟨(R u65 Z845 65),Z6387,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2260,(R (R Z7607 u40 40) u104 104),Z2260,Z2260⟩,Z3733,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5266,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6879,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u56 Z2672 56),(R Z4084 u106 106)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1700 65),Z7080,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2961 121),Z4419⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5606,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7337,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3439,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R Z915 u90 90),Z6732,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z7692 u28 28) u40 40) u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3780,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5319 u27 27) u90 90) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z6927 u40 40) u104 104),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R (R Z2718 u84 84) u120 120),(R (R (R Z4254 u27 27) u90 90) u91 91)⟩,⟨⟨Z450,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z450,Z450⟩,⟨(R Z1764 u106 106),(R Z7130 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u121 Z3046 121),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u71 Z739 71),(R (R Z5676 u107 107) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z2126 121),(R (R Z7481 u40 40) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3530,(R (R (R Z4812 u27 27) u76 76) u91 91)⟩,⟨⟨(R u20 Z986 20),Z6760,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2454,(R (R (R Z7759 u28 28) u40 40) u104 104),Z2454,Z2454⟩,Z3859,Z4979⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5364 u90 90) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1555,Z6980,Z1555,Z1555⟩,(R u56 Z2826 56),(R (R Z4315 u27 27) u91 91)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5482 u27 27) u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1833,(R Z7192 u28 28),Z1833,Z1833⟩,(R u62 (R u57 Z3130 57) 62),Z4643⟩,⟨⟨Z780,(R (R Z5779 u106 106) u117 117),Z780,Z780⟩,⟨Z2244,Z7520,Z2244,Z2244⟩,Z3616,(R (R Z4850 u76 76) u107 107)⟩,⟨⟨Z1079,(R Z6796 u28 28),Z1079,Z1079⟩,⟨Z2560,(R (R Z7843 u40 40) u104 104),Z2560,Z2560⟩,Z3882,(R Z5020 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R Z6841 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2645,(R Z4026 u76 76)⟩,⟨⟨(R u71 Z328 71),(R Z5417 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1644 94),Z7055,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u57 Z2940 57),(R (R Z4362 u27 27) u91 91)⟩,⟨⟨Z647,Z5536,Z647,Z647⟩,⟨Z1919,Z7274,Z1919,Z1919⟩,Z3341,(R Z4750 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z6551 u28 28) u40 40) u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z7623 u40 40) u104 104),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3739,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5280 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1242 57),(R Z6891 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u56 (R u20 Z2679 20) 56),Z4113⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5445 u27 27) u91 91) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1724,(R (R Z7090 u40 40) u104 104),Z1724,Z1724⟩,(R u62 (R u57 Z2966 57) 62),(R Z4434 u107 107)⟩,⟨⟨(R u94 Z692 94),(R Z5617 u107 107),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u71 Z2016 71),Z7400,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3447,(R (R (R Z4799 u27 27) u76 76) u91 91)⟩,⟨⟨(R Z966 u84 84),Z6737,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2404,Z7716,Z2404,Z2404⟩,Z3801,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1469 u30 30),Z6933,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2744,(R Z4263 u90 90)⟩,⟨⟨Z459,(R (R (R Z5468 u27 27) u91 91) u106 106),Z459,Z459⟩,⟨(R Z1813 u107 107),Z7148,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z3093 u28 28) u64 64),(R Z4570 u106 106)⟩,⟨⟨(R u71 Z746 71),(R Z5715 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2157 u46 46),Z7494,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3564,(R Z4830 u76 76)⟩,⟨⟨Z1032,Z6768,Z1032,Z1032⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7763 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3864,(R Z4992 u106 106)⟩⟩,⟨⟨⟨Z267,(R (R Z5376 u90 90) u106 106),Z267,Z267⟩,⟨Z1588,(R (R (R Z6996 u28 28) u40 40) u104 104),Z1588,Z1588⟩,Z2869,(R (R Z4322 u27 27) u91 91)⟩,⟨⟨Z550,(R (R Z5487 u27 27) u91 91),Z550,Z550⟩,⟨Z1846,Z7202,Z1846,Z1846⟩,Z3211,Z4670⟩,⟨⟨Z800,(R Z5800 u107 107),Z800,Z800⟩,⟨Z2248,(R (R Z7547 u40 40) u104 104),Z2248,Z2248⟩,Z3647,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩,⟨⟨Z1095,Z6802,Z1095,Z1095⟩,⟨Z2589,Z7849,Z2589,Z2589⟩,Z3886,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5218 u27 27) u91 91) u117 117),Z35,Z35⟩,⟨(R u56 Z1191 56),(R (R Z6858 u40 40) u104 104),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2660,(R Z4058 u90 90)⟩,⟨⟨(R u71 Z332 71),(R (R Z5424 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1663 1),Z7064,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2944 57),Z4375⟩,⟨⟨Z653,(R Z5552 u107 107),Z653,Z653⟩,⟨Z1924,(R (R Z7285 u40 40) u104 104),Z1924,Z1924⟩,Z3382,(R Z4776 u76 76)⟩,⟨⟨(R u20 Z875 20),Z6717,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2310,Z7631,Z2310,Z2310⟩,Z3759,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5299 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6905,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u56 (R u20 Z2685 20) 56),(R (R Z4195 u27 27) u91 91)⟩,⟨⟨(R u65 Z424 65),(R (R Z5449 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1744,(R (R Z7102 u40 40) u104 104),Z1744,Z1744⟩,Z3018,(R Z4455 u117 117)⟩,⟨⟨(R u7 Z710 7),Z5630,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2022 71),(R (R Z7439 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3458,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106)⟩,⟨⟨(R u20 Z971 20),Z6746,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2430,(R (R (R Z7736 u28 28) u40 40) u104 104),Z2430,Z2430⟩,Z3823,(R (R (R Z4956 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5333 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1485,(R Z6949 u28 28),Z1485,Z1485⟩,(R u62 Z2781 62),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z5473 u27 27) u91 91) u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1818,Z7156,Z1818,Z1818⟩,Z3107,(R Z4586 u106 106)⟩,⟨⟨Z758,(R Z5748 u117 117),Z758,Z758⟩,⟨Z2196,Z7500,Z2196,Z2196⟩,Z3570,(R Z4838 u76 76)⟩,⟨⟨Z1046,(R Z6783 u28 28),Z1046,Z1046⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7808 u40 40) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3874,Z5010⟩⟩,⟨⟨⟨Z294,(R (R Z5382 u90 90) u107 107),Z294,Z294⟩,⟨(R Z1602 u91 91),(R (R Z7027 u40 40) u104 104),(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R (R Z2875 u117 117) u120 120),(R (R (R Z4334 u27 27) u91 91) u107 107)⟩,⟨⟨Z557,(R (R (R Z5495 u27 27) u91 91) u117 117),Z557,Z557⟩,⟨Z1860,Z7211,Z1860,Z1860⟩,(R Z3235 u64 64),Z4731⟩,⟨⟨(R Z807 u76 76),Z5817,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2252,Z7566,Z2252,Z2252⟩,Z3708,(R (R Z4863 u76 76) u106 106)⟩,⟨⟨(R Z1102 u30 30),(R Z6808 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2610 u122 122),(R Z3983 u76 76),Z5034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16801 ok16801)
