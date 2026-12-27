import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s27433 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856096297046) (lf 90117) (lf 90117)) (node (lf 53330676293657) (lf 7305577260705321746440) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259970569) (lf 7969930271034297679894) (lf 57729259970569) (lf 57729259970569)) (lf 2023603)) (node (node (lf 221195) (lf 123151745466392) (lf 221195) (lf 221195)) (node (lf 1333122667527847972) (lf 936849886690279432) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1008921229322190992) (lf 999900283486847014) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326217)) (node (node (lf 14026940557) (lf 16644407416) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 7674566187574735667212) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 8560262142076933308496) (lf 120410684874907) (lf 120410684874907)) (lf 3457353)) (node (node (lf 85232590957989897410068490) (lf 125358956036180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557171361) (lf 936849887495585812) (lf 106115557171361) (lf 106115557171361)) (lf 128108474425541) (lf 13691346968))) (node (node (node (lf 1335431) (lf 85767544340504) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079184) (lf 7453160220494521352200) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8043708269824413548682) (lf 828753601639006240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1693419988264484952)) (node (node (lf 112710479093893) (lf 125355869569052) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460059277) (lf 7969885227341442498568) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531272257522515988) (lf 1044936280431722544) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162391)) (node (node (lf 10403111059) (lf 126450683002932) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 6272568606372032331796) (lf 16644571321) (lf 16644571321)) (lf 12913153249393756454942) (lf 3490135)) (node (node (lf 15944730714125) (lf 16643981398) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 7969930269934786052116) (lf 5033746499) (lf 5033746499)) (lf 131407277777063) (lf 85770967351324))) (node (node (node (lf 2483200005) (lf 15301247000) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 7969714090555602108424) (lf 12013887651) (lf 12013887651)) (node (lf 990906280989769868) (lf 7969930276531855818784) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105565)) (node (node (lf 647199) (lf 981870486714220572) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 6051198665889813790732) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 909835988728627270) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 10000416900) (lf 13690896456) (lf 10000416900) (lf 10000416900)) (node (lf 855786745484361882) (lf 6051252713483388846100) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457315920) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 1103490770289606676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459212463588810756) (lf 7969714098252183502870) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 860263) (lf 9060384820))) (node (node (node (lf 581639) (lf 123151745351704) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 8560036922513145774088) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966989007) (lf 7674737337554715590692) (lf 14966989007) (lf 14966989007)) (lf 2105593)) (node (node (lf 1695919) (lf 15302230068) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 7231799293808627335180) (lf 4362477615) (lf 4362477615)) (node (lf 103972048137830297584074776) (lf 8560181067388035842110) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3391803)) (node (node (lf 48929945346069) (lf 1867848) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299262110) (lf 6494001592850987663380) (lf 864796144299262110) (lf 864796144299262110)) (lf 123709622460577) (lf 3219847)) (node (node (lf 6375858207) (lf 5682227753418909384712) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 7969786155846221561878) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 909393) (lf 12483387450)))) (node (node (node (node (lf 155659) (lf 136348502523990) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 8191020976244990836744) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745161) (lf 6125039693076896153626) (lf 57730333745161) (lf 57730333745161)) (lf 1108019663920054450)) (node (node (lf 1269899) (lf 125358956036120) (lf 1269899) (lf 1269899)) (node (lf 1342104577880973322) (lf 1071957875511640072) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 123159329734800) (lf 7674728331454972461094) (lf 123159329734800) (lf 123159329734800)) (lf 3260685)) (node (node (lf 11879587985) (lf 981890277923356724) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856916) (lf 7305658327697637818380) (lf 169328347856916) (lf 169328347856916)) (lf 990912328639266970) (lf 3244363)) (node (node (lf 120409073885339) (lf 125359358738516) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197695649) (lf 7305766418486741418004) (lf 141300197695649) (lf 141300197695649)) (lf 1099005867797004452) (lf 9328836632))) (node (node (node (lf 1597579) (lf 10469212184) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 8559964864919107715080) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082885) (lf 7969741125347505913888) (lf 114912724082885) (lf 114912724082885)) (lf 141303956300009)) (node (node (lf 7526974222789667537028) (lf 981870486713958428) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 8560199052099731406856) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470487) (lf 8191237171017337569328) (lf 52232641470487) (lf 52232641470487)) (lf 3326231)) (node (node (lf 14161240211) (lf 1117012562409111604) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 7305586274501646270484) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101321435) (lf 3359067)) (node (node (lf 88521223397517) (lf 1117018066544164954) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 5903651740395191353366) (lf 13624713411) (lf 13624713411)) (lf 131407143526599) (lf 1008892087498440732))) (node (node (node (lf 11074084997) (lf 112162668757016) (lf 11074084997) (lf 11074084997)) (node (lf 3557072901) (lf 828752500516749320) (lf 3557072901) (lf 3557072901)) (node (lf 5436465227) (lf 7969741127546529169444) (lf 5436465227) (lf 5436465227)) (lf 140753864720572)) (node (node (lf 1187975) (lf 10469670940) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 828743704692031500) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 1044943977549987910) (lf 53332287332425) (lf 53332287332425)) (lf 3195179)) (node (node (lf 5838675991) (lf 5772050504) (lf 5838675991) (lf 5838675991)) (node (lf 12953559213) (lf 7010483405318030360596) (lf 12953559213) (lf 12953559213)) (lf 123710025212121) (lf 3359091)) (node (node (lf 8117414155484147122316) (lf 134702523793446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112163408068740) (lf 6493992586751244533782) (lf 112163408068740) (lf 112163408068740)) (lf 860233) (lf 119856096297012))) (node (node (node (lf 1630343) (lf 123158993305624) (lf 1630343) (lf 1630343)) (node (lf 126455515504774) (lf 8560054936911655288840) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040714443) (lf 828755801064947750) (lf 16040714443) (lf 16040714443)) (lf 17249018049)) (node (node (lf 2214731789) (lf 11543412808) (lf 2214731789) (lf 2214731789)) (node (lf 4362477585) (lf 6051225687487578062860) (lf 4362477585) (lf 4362477585)) (node (lf 16644833497) (lf 7969885260326791331908) (lf 16644833497) (lf 16644833497)) (lf 3522881)) (node (node (lf 18143619751945) (lf 119860458373206) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 7674593213570546450452) (lf 175926223028256) (lf 175926223028256)) (lf 8302034753247350751392) (lf 85771235328007)) (node (node (lf 14966595743) (lf 7674476113383164837896) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 972878684648833046) (lf 40136939708425) (lf 40136939708425)) (lf 860209) (lf 5637734407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436177510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 5903633718300100444168) (lf 106113677893777) (lf 106113677893777)) (node (lf 99135754527527676485861384) (lf 7674566195271317061658) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121147479)) (node (node (lf 9887580933094851559428) (lf 1035951066443415576) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 7305793433487435923464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 7969885243834116915238) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 1204243) (lf 589876) (lf 1204243) (lf 1204243)) (node (lf 7986274327) (lf 972878683977744396) (lf 7986274327) (lf 7986274327)) (lf 15101305037) (lf 3211601)) (node (node (lf 6862900449933387776138) (lf 136354743648340) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445602264933595545760) (lf 7969876226739257507860) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1892455) (lf 126452897726488))) (node (node (node (lf 7158066364012550996100) (lf 11543412760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6644129827) (lf 7305604282303086018568) (lf 6644129827) (lf 6644129827)) (node (lf 112713566560397) (lf 891813892027105312) (lf 112713566560397) (lf 112713566560397)) (lf 141303956185273)) (node (node (lf 139275) (lf 1116978477548339228) (lf 139275) (lf 139275)) (node (lf 846771849111306380) (lf 8191327221019652587528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511405016791359471638) (lf 7969930285327948841008) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195163)) (node (node (lf 46731190542357) (lf 16643981364) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 6051225691885624573972) (lf 105015911276715) (lf 105015911276715)) (lf 14967070927) (lf 3211615)) (node (node (lf 103914386186389) (lf 1103463281693196296) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 8191048005539336503318) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394278) (lf 11543830614))) (node (node (node (lf 13221601413) (lf 125356808290328) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642914) (lf 8560027915313891016712) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 7305703376888051138596) (lf 5302214727) (lf 5302214727)) (lf 16577847519)) (node (node (lf 1302667) (lf 1035913683047989276) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 7453151215494289850380) (lf 16040468655) (lf 16040468655)) (node (lf 48933972287513) (lf 1044949475108126800) (lf 48933972287513) (lf 48933972287513)) (lf 3391797)) (node (node (lf 84023517438318590189256710) (lf 136347495596104) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 7969714097152671875092) (lf 1564735) (lf 1564735)) (lf 141302345490649) (lf 3375481)) (node (node (lf 2214846487) (lf 134703463465030) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 828753600967917590) (lf 56630687899719) (lf 56630687899719)) (lf 16644907238) (lf 425991))) (node (node (node (lf 79791760533807327459983364) (lf 5772050456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046750245) (lf 7674638242969750470664) (lf 7046750245) (lf 7046750245)) (node (lf 1712209) (lf 7969786164642314584102) (lf 1712209) (lf 1712209)) (lf 3227907)) (node (node (lf 3288473609) (lf 15302230100) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 7305604284502109274124) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794139) (lf 8560226106682844512324) (lf 1794139) (lf 1794139)) (lf 3227973)) (node (node (lf 10330320810210796666888) (lf 1117012568046501978) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115691421873) (lf 828755799856988180) (lf 106115691421873) (lf 106115691421873)) (lf 9445746396616225063072) (lf 85771235328024)) (node (node (lf 12819095703) (lf 5682263782215928414216) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 7453367393773962166294) (lf 57730333745223) (lf 57730333745223)) (lf 974899) (lf 1105992)))) (node (node (node (node (lf 1335429) (lf 837755296490422296) (lf 1335429) (lf 1335429)) (node (lf 864779649745649808) (lf 6493929528659879837704) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113813212455107) (lf 972878684917268506) (lf 113813212455107) (lf 113813212455107)) (lf 2040055)) (node (node (lf 95118293082253) (lf 94568469397532) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 8191237149027105013768) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 882806693846089776) (lf 14698569875) (lf 14698569875)) (lf 3178773)) (node (node (lf 10134659219) (lf 15301509172) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 7969930265536739541004) (lf 16644571321) (lf 16644571321)) (lf 53332690034775) (lf 3391829)) (node (node (lf 8043618172539877081226) (lf 1117012562409111638) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 7674737328758622568468) (lf 1597507) (lf 1597507)) (lf 131407277777123) (lf 85770967089180))) (node (node (node (lf 4630585349) (lf 136350985551896) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 828750301493461000) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301325) (lf 7305793446681575456800) (lf 121510062301325) (lf 121510062301325)) (lf 9445854497302812360888)) (node (node (lf 647185) (lf 1008892084880998428) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 8781695088973470040072) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 1044939579503476798) (lf 66526426882133) (lf 66526426882133)) (lf 3375389)) (node (node (lf 83418980732527781374738436) (lf 12885590080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221098) (lf 7305604288900155785236) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332690018385) (lf 3342687)) (node (node (lf 121506840682645) (lf 1103490769484300296) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 7010483406417541988374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 123156846174304))) (node (node (node (lf 1105927) (lf 12885426200) (lf 1105927) (lf 1105927)) (node (lf 125355869642884) (lf 7231871349203642138632) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 8781442902787499622436) (lf 7449731143) (lf 7449731143)) (lf 140753999085790)) (node (node (lf 1433735) (lf 9150593952646429409308) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 8559955859918876213260) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 7969876249829001691198) (lf 66526963769369) (lf 66526963769369)) (lf 3408183)) (node (node (lf 10604437638) (lf 14630469704) (lf 10604437638) (lf 10604437638)) (node (lf 12953575599) (lf 7305649324896429572116) (lf 12953575599) (lf 12953575599)) (lf 123709890961617) (lf 3473785)) (node (node (lf 4228112411) (lf 1103500669115629636) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 7969741119849947774998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1648378493358686254) (lf 112162669420602))) (node (node (node (lf 9195012228) (lf 126450682986520) (lf 9195012228) (lf 9195012228)) (node (lf 3288637449) (lf 855785093397463048) (lf 3288637449) (lf 3288637449)) (node (lf 12396644407632502259728) (lf 891813892429758502) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178761)) (node (node (lf 5436219409) (lf 1117012565899018330) (lf 5436219409) (lf 5436219409)) (node (lf 105564995944592) (lf 6125039685380314759180) (lf 105564995944592) (lf 105564995944592)) (node (lf 1558295504352788506) (lf 8560226107782356140102) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227975)) (node (node (lf 1269787) (lf 123151745466452) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 7969786154746709934100) (lf 106115691323553) (lf 106115691323553)) (lf 15369789635) (lf 102263641554968)) (node (node (lf 35736342732825) (lf 6493920521460625080328) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874309) (lf 7674737329858134196246) (lf 57729796874309) (lf 57729796874309)) (lf 2007251) (lf 9060401236))))) (node (node (node (node (node (lf 155653) (lf 123154362794070) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 7453151213295266594824) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333810761) (lf 8560226081394077073430) (lf 57730333810761) (lf 57730333810761)) (lf 1859795)) (node (node (lf 352267) (lf 15301525528) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 972878683709308936) (lf 1400875) (lf 1400875)) (node (lf 114912791199888) (lf 1044936279760633894) (lf 114912791199888) (lf 114912791199888)) (lf 3178765)) (node (node (lf 10805715081) (lf 1008908577555300404) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 7969714092754625363980) (lf 12550824083) (lf 12550824083)) (lf 999920078253867210) (lf 3490121)) (node (node (lf 120407194837147) (lf 1035947767908483156) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557105825) (lf 972878684514615316) (lf 106115557105825) (lf 106115557105825)) (lf 128108474425509) (lf 9060384792))) (node (node (node (lf 1597575) (lf 85767678558232) (lf 1597575) (lf 1597575)) (node (lf 1008911880453062800) (lf 7674521149379438624776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 927853687049044106) (lf 7231871362397781671968) (lf 927853687049044106) (lf 927853687049044106)) (lf 206716307161192)) (node (node (lf 112711552835717) (lf 11544002588) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 8191246156226359771144) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232775721031) (lf 7305793455477668479024) (lf 52232775721031) (lf 52232775721031)) (lf 3211543)) (node (node (lf 12013723795) (lf 704564) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 6493929535256949604372) (lf 1531963) (lf 1531963)) (lf 12913153249393488019486) (lf 3178841)) (node (node (lf 18143888187405) (lf 123159932829786) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 8560226080294565445652) (lf 5570617411) (lf 5570617411)) (lf 135805324288199) (lf 85771235786780))) (node (node (node (lf 4630683653) (lf 126450682724376) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 8560009900915381501960) (lf 15235113123) (lf 15235113123)) (node (lf 990904631520952460) (lf 6494001601647080685604) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105533)) (node (node (lf 647215) (lf 1008892084881096732) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 6124985642184786214924) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 936857586492899398) (lf 66526426882121) (lf 66526426882121)) (lf 3326241)) (node (node (lf 85771907383428) (lf 13690912840) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559227) (lf 6125039689778361270292) (lf 12953559227) (lf 12953559227)) (lf 1585320401457315872) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 1103489670912180246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840311491) (lf 8191075027137100775446) (lf 125907840311491) (lf 125907840311491)) (lf 7047274569) (lf 9328820276))) (node (node (node (lf 1122439) (lf 589848) (lf 1122439) (lf 1122439)) (node (lf 95668720124038) (lf 828755799051681800) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040730831) (lf 7969885242734605287460) (lf 16040730831) (lf 16040730831)) (lf 2105569)) (node (node (lf 7600842271574581133446) (lf 1409076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 401455) (lf 7305586270103599759372) (lf 401455) (lf 401455)) (node (lf 103972048137830297449857048) (lf 7969930293024530235454) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3350935)) (node (node (lf 18143619768329) (lf 136354743648328) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 828753600833699860) (lf 1581121) (lf 1581121)) (lf 141302345441441) (lf 3416479)) (node (node (lf 10805829787) (lf 5903588682303826657288) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 882806692101259286) (lf 44535120453701) (lf 44535120453701)) (lf 7449944145) (lf 105562176553024)))) (node (node (node (node (lf 548875) (lf 125359359058016) (lf 548875) (lf 548875)) (node (lf 106113677910173) (lf 8559955857719852957704) (lf 106113677910173) (lf 106113677910173)) (node (lf 99135754527527676485877828) (lf 828750302701420570) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2040053)) (node (node (lf 1400971) (lf 1035947767908483096) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 7305766411889671651336) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 7969876236634862157862) (lf 1728595) (lf 1728595)) (lf 3326221)) (node (node (lf 14027071633) (lf 12885426228) (lf 14027071633) (lf 14027071633)) (node (lf 169328347742228) (lf 7231916387398939181068) (lf 169328347742228) (lf 169328347742228)) (lf 15101305051) (lf 3260747)) (node (node (lf 102815008776339) (lf 15033172052) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197630113) (lf 8560145015501272629268) (lf 141300197630113) (lf 141300197630113)) (lf 9003056068993060733092) (lf 119856096296984))) (node (node (node (lf 1335443) (lf 1116978477548142616) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 5903651732698609958920) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301387) (lf 7231916398394055458848) (lf 121510062301387) (lf 121510062301387)) (lf 136905775456441)) (node (node (lf 7527046280383705464964) (lf 125354794975260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580123812) (lf 7969930263337716285448) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641372183) (lf 7674737344151785357360) (lf 52232641372183) (lf 52232641372183)) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 15033172020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 7674521155976508391444) (lf 105016045559979) (lf 105016045559979)) (lf 123710025195679) (lf 3391835)) (node (node (lf 103914654638235) (lf 136354072559706) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161584323) (lf 7231817313704694988822) (lf 14161584323) (lf 14161584323)) (lf 135805726941383) (lf 11543863348))) (node (node (node (lf 13221568645) (lf 102260219002904) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 7305649318299359805448) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 8560036937906308562980) (lf 5436465223) (lf 5436465223)) (lf 17249001695)) (node (node (lf 1302673) (lf 1116978477548601372) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 7010429357724455305228) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 972888582535184458) (lf 66526963769429) (lf 66526963769429)) (lf 3309867)) (node (node (lf 47830836371475) (lf 123151745450056) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559197) (lf 7231844334202947633172) (lf 12953559197) (lf 12953559197)) (lf 123710025212113) (lf 3391859)) (node (node (lf 8117414157133615890572) (lf 1103490771497566246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125357547602052) (lf 7674584207470803320854) (lf 125357547602052) (lf 125357547602052)) (lf 136904835916005) (lf 123154631229492))) (node (node (node (lf 1122313) (lf 15302492184) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 828759097586614280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 828759099599880230) (lf 14966972615) (lf 14966972615)) (lf 17248821441)) (node (node (lf 3288473613) (lf 1409096) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 6125012663782550487052) (lf 106114751783085) (lf 106114751783085)) (node (lf 2031833) (lf 8560181070686570725444) (lf 2031833) (lf 2031833)) (lf 3547567)) (node (node (lf 48930482233365) (lf 126457528238166) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187619047604256) (lf 7969741118750436147220) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 9445746397716005191840) (lf 13691314187)) (node (node (lf 10671579287) (lf 7969624018563054534664) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 1044936278686892054) (lf 48933703852103) (lf 48933703852103)) (lf 663601) (lf 9060401224)))) (node (node (node (node (lf 1106053) (lf 1117019160754192486) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 6051207670890045292552) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 7969714100451206758426) (lf 1663051) (lf 1663051)) (lf 991351)) (node (node (lf 9887580933094851559428) (lf 15033171992) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 783720904639398026) (lf 7453367386077380771848) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586627) (lf 8560181054193896308774) (lf 6107586627) (lf 6107586627)) (lf 3260687)) (node (node (lf 1543675923) (lf 15302492212) (lf 1543675923) (lf 1543675923)) (node (lf 1396180759832051734) (lf 7305793435686459179020) (lf 1396180759832051734) (lf 1396180759832051734)) (lf 15101304989) (lf 3244369)) (node (node (lf 8043492070650799079562) (lf 16643981396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595480224) (lf 8191237155624174780436) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 57731273252903) (lf 1138712))) (node (node (node (lf 872488965) (lf 119858310889496) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 7969687068957837836296) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849485) (lf 972878685319921696) (lf 121509793849485) (lf 121509793849485)) (lf 141303956054201)) (node (node (lf 139271) (lf 864776895999770652) (lf 139271) (lf 139271)) (node (lf 846773498580074636) (lf 8560262102494514708488) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1777753) (lf 8191327243009885143088) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 46732801155093) (lf 1008908577555529786) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 6125012668180596998164) (lf 105015911276699) (lf 105015911276699)) (lf 14967070879) (lf 3244383)) (node (node (lf 103914386186381) (lf 1103464381204840456) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 6125039690877872898070) (lf 15235342531) (lf 15235342531)) (lf 8781695141208057757862) (lf 11543863382))) (node (node (node (lf 11074183301) (lf 12482723864) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8781388844198808289288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 7674638258362913259556) (lf 6375989323) (lf 6375989323)) (lf 16577847487)) (node (node (lf 1433739) (lf 1116978477548617756) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 7674512144379207122956) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 1044953873154637912) (lf 66526426865689) (lf 66526426865689)) (lf 3506485)) (node (node (lf 86871553228934) (lf 123151745466440) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592315) (lf 8560009907512451268628) (lf 4362592315) (lf 4362592315)) (lf 123710025179297) (lf 3408249)) (node (node (lf 4228128799) (lf 134705745166440) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 7231871356900223533078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16644907236) (lf 1105972))) (node (node (node (lf 79174032212100) (lf 119852807913496) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288653833) (lf 7969786148149640167432) (lf 3288653833) (lf 3288653833)) (node (lf 6510223439) (lf 8560081975002093977638) (lf 6510223439) (lf 6510223439)) (lf 3326211)) (node (node (lf 5435957257) (lf 1409108) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 7674539165976971395084) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 8191327254005001420868) (lf 52232909840411) (lf 52232909840411)) (lf 3342661)) (node (node (lf 10330573015638421454868) (lf 125359359623264) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691421857) (lf 828759098391920660) (lf 106115691421857) (lf 106115691421857)) (lf 1859683) (lf 11543863320)) (node (node (lf 14966579351) (lf 5903624711100845686792) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 7674728322658879438870) (lf 48933166964745) (lf 48933166964745)) (lf 679987) (lf 1138760)))) (node (node (node (node (lf 1597573) (lf 864776894657298456) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 828744803935240200) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410416455883) (lf 7674737332057157451802) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791)) (node (node (lf 112710479126669) (lf 112161730035740) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 8560172030501967134728) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860928987282) (lf 891813893100847152) (lf 119860928987282) (lf 119860928987282)) (lf 3195157)) (node (node (lf 10403094675) (lf 126450682986548) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 5682272796012252938260) (lf 16644571321) (lf 16644571321)) (lf 53332690001951) (lf 3490133)) (node (node (lf 1286173) (lf 125359358738518) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 7969885233938512265236) (lf 4765294659) (lf 4765294659)) (lf 128108608643271) (lf 85771235524636))) (node (node (node (lf 1409392645) (lf 4832264216) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 7231844327605877866504) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 8560172043696106668064) (lf 121509793800333) (lf 121509793800333)) (lf 9445854497302812229816)) (node (node (lf 385035) (lf 10469572636) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 5534689831825006821388) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603545) (lf 891820490707484740) (lf 48934106603545) (lf 48934106603545)) (lf 3178785)) (node (node (lf 85771907383428) (lf 981890277923536960) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844221082) (lf 7674539170375017906196) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332690018337) (lf 3408225)) (node (node (lf 103914654638221) (lf 1103500665089097736) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 7231844335302459260950) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 136350985674872))) (node (node (node (lf 73735) (lf 13690798104) (lf 73735) (lf 73735)) (node (lf 319523) (lf 7305658325498614562824) (lf 319523) (lf 319523)) (node (lf 7449862223) (lf 891813892295540772) (lf 7449862223) (lf 7449862223)) (lf 140753999085758)) (node (node (lf 1695879) (lf 136349911810076) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 8781316788803793485836) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 8191237178713918963774) (lf 66526426767385) (lf 66526426767385)) (lf 3424567)) (node (node (lf 86871553228934) (lf 1035951066443415624) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575583) (lf 7674584206371291693076) (lf 12953575583) (lf 12953575583)) (lf 123709890961569) (lf 3506553)) (node (node (lf 6375596059) (lf 1103500669249847366) (lf 6375596059) (lf 6375596059)) (node (lf 113263053914246) (lf 828759098526138390) (lf 113263053914246) (lf 113263053914246)) (lf 16040911055) (lf 102263910203450))) (node (node (node (lf 9664798854) (lf 688152) (lf 9664798854) (lf 9664798854)) (node (lf 7046832165) (lf 882806691161735176) (lf 7046832165) (lf 7046832165)) (node (lf 123709085573325) (lf 909828290939273254) (lf 123709085573325) (lf 123709085573325)) (lf 3211529)) (node (node (lf 9731940489) (lf 125359359361120) (lf 9731940489) (lf 9731940489)) (node (lf 434227) (lf 828750301761896460) (lf 434227) (lf 434227)) (node (lf 122610245066955) (lf 8560262136579375169606) (lf 122610245066955) (lf 122610245066955)) (lf 3260743)) (node (node (lf 50031738724379) (lf 15301525588) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744817) (lf 8560081965106489327636) (lf 141300197744817) (lf 141300197744817)) (lf 15369789603) (lf 102263909990424)) (node (node (lf 53328528777241) (lf 828743704423596040) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 8191246163922941165590) (lf 44535120437257) (lf 44535120437257)) (lf 2007219) (lf 9328836692))))) (node (node (node (node (node (lf 548869) (lf 123154631229526) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 7674512142180183867400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852041) (lf 8560262110191096102934) (lf 48933703852041) (lf 48933703852041)) (lf 1859763)) (node (node (lf 614411) (lf 126450683002904) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 999900281473581064) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322190992) (lf 1071957877524906022) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195149)) (node (node (lf 11879456905) (lf 12482723892) (lf 11879456905) (lf 11879456905)) (node (lf 102266595197074) (lf 7305649320498383061004) (lf 102266595197074) (lf 102266595197074)) (lf 999920078253867162) (lf 3162443)) (node (node (lf 102814874558611) (lf 14630469716) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288670369) (lf 999900282278887444) (lf 106115288670369) (lf 106115288670369)) (lf 128108474179749) (lf 9328820248))) (node (node (node (lf 1204363) (lf 125354794778648) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 7969669054559328321544) (lf 1335331) (lf 1335331)) (node (lf 981897982156300426) (lf 7305658338692754096160) (lf 981897982156300426) (lf 981897982156300426)) (lf 206716307161176)) (node (node (lf 112711552966797) (lf 1116987276057837596) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 8560181037701221892104) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 7674728336952530599984) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 14161207443) (lf 1035947767908483124) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 828744804740546580) (lf 34638576050203) (lf 34638576050203)) (lf 12913148743045081579550) (lf 3211609)) (node (node (lf 1279039888305635340) (lf 9150593986731289870426) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6644359235) (lf 8560262109091584475156) (lf 6644359235) (lf 6644359235)) (lf 135805324288167) (lf 85770967367708))) (node (node (node (lf 9463472261) (lf 426008) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 6125057697579801018376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990906280989720716) (lf 828753601907441700) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007229)) (node (node (lf 81605370723245044590002182) (lf 125354795237404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 6272559594774731063308) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 972886383511928902) (lf 48934106505241) (lf 48934106505241)) (lf 3457321)) (node (node (lf 10470203524) (lf 126457528238152) (lf 10470203524) (lf 10470203524)) (node (lf 12685107373) (lf 6493974571253223391252) (lf 12685107373) (lf 12685107373)) (lf 1585320401457250336) (lf 3309935)) (node (node (lf 8117414157133615939732) (lf 1103490770423824406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840311429) (lf 8560009908611962896406) (lf 125907840311429) (lf 125907840311429)) (lf 8121032777) (lf 9060401204))) (node (node (node (lf 1237127) (lf 136347495497752) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 7305676339897124077576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 7969930278730879074340) (lf 13893198023) (lf 13893198023)) (lf 2105537)) (node (node (lf 1187857) (lf 125356809224250) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 7674521151578461880332) (lf 4362477615) (lf 4362477615)) (node (lf 16644833497) (lf 7453376426261984362564) (lf 16644833497) (lf 16644833497)) (lf 3408193)) (node (node (lf 48930482233367) (lf 16643981384) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356162593) (lf 7231871355800711905300) (lf 35738356162593) (lf 35738356162593)) (lf 141302345375905) (lf 3383707)) (node (node (lf 10805829783) (lf 828739306377019400) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 891813891356016662) (lf 48933166964805) (lf 48933166964805)) (lf 7449944113) (lf 105557948629003)))) (node (node (node (node (lf 286739) (lf 1035951068658057312) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 8781316786604770230280) (lf 123705863954589) (lf 123705863954589)) (node (lf 99135754527523827993837576) (lf 7231844337501482516506) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2007269)) (node (node (lf 1663115) (lf 14630469656) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 7674701293364533772296) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 8191237165519779430438) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 14027202705) (lf 5637734452) (lf 14027202705) (lf 14027202705)) (node (lf 3422871575) (lf 7305703363693911605260) (lf 3422871575) (lf 3422871575)) (lf 14832853197) (lf 3342667)) (node (node (lf 120409073901723) (lf 1117015860944044116) (lf 120409073901723) (lf 120409073901723)) (node (lf 7121298999747529801888) (lf 7305793440084505690132) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1099004218327990436) (lf 123154362794008))) (node (node (node (lf 1597587) (lf 11543150616) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 828747002958528520) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082829) (lf 7305703374689027883040) (lf 114912724082829) (lf 114912724082829)) (lf 136905775325369)) (node (node (lf 7527046286980976582794) (lf 1035913683047710748) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 8191291192222633558024) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 65427317907479) (lf 7969885249331675054128) (lf 65427317907479) (lf 65427317907479)) (lf 3490073)) (node (node (lf 1220629) (lf 1867828) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 7969669061156398088212) (lf 105016045559963) (lf 105016045559963)) (lf 15101321423) (lf 3440987)) (node (node (lf 121506840682651) (lf 1117019166726881382) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 7305604289999667413014) (lf 15235326147) (lf 15235326147)) (lf 131407143297191) (lf 102266125246522))) (node (node (node (lf 10000375941) (lf 102260353220632) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 7674584199774221926408) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 828759099465662500) (lf 6376005711) (lf 6376005711)) (lf 17249001663)) (node (node (lf 1433745) (lf 1008892084881113116) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 7231790286609372577804) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332377) (lf 1044946176573243466) (lf 53332287332377) (lf 53332287332377)) (lf 3326251)) (node (node (lf 5838659603) (lf 126450682986568) (lf 5838659603) (lf 5838659603)) (node (lf 12684992669) (lf 7305631310497920057364) (lf 12684992669) (lf 12684992669)) (lf 123710025212065) (lf 3424627)) (node (node (lf 1302559) (lf 1103489672657010736) (lf 1302559) (lf 1302559)) (node (lf 125358017388676) (lf 7969732112650693017622) (lf 125358017388676) (lf 125358017388676)) (lf 136355080093924) (lf 126452897726516))) (node (node (node (lf 4899086345) (lf 126457528238104) (lf 4899086345) (lf 4899086345)) (node (lf 3288653861) (lf 7231916385199915925512) (lf 3288653861) (lf 3288653861)) (node (lf 16040714439) (lf 7305703377987562766374) (lf 16040714439) (lf 16040714439)) (lf 3162371)) (node (node (lf 5435957261) (lf 13691617366) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 828747003226963980) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644833497) (lf 7969930296323065118788) (lf 16644833497) (lf 16644833497)) (lf 3178821)) (node (node (lf 48929945329673) (lf 136353133035606) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926222913568) (lf 8191102047635353419796) (lf 175926222913568) (lf 175926222913568)) (lf 9445746397716005126304) (lf 9060401163)) (node (node (lf 12819095707) (lf 8559919828922833928200) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 8191210135125922136086) (lf 57729796874311) (lf 57729796874311)) (lf 7047094321) (lf 123154362794056)))) (node (node (node (node (lf 1138821) (lf 16644137080) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 6124994647185017716744) (lf 123708011454621) (lf 123708011454621)) (node (lf 1486230763019452426) (lf 828753601236353050) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 7986798679)) (node (node (lf 1206973497100812292) (lf 1867800) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 837765199746654346) (lf 7674728314962298044424) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107586579) (lf 7969930279830390702118) (lf 6107586579) (lf 6107586579)) (lf 3293455)) (node (node (lf 1812111379) (lf 1671220) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759026647062) (lf 7674737324360576057356) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 14832738461) (lf 3342673)) (node (node (lf 8043618172539944263818) (lf 125358956036182) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445602264933327044768) (lf 8560172037099036901396) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 65428391780423) (lf 136348502523928))) (node (node (node (lf 1409359877) (lf 15302230040) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 6125039683181291503624) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301381) (lf 1044936279357980704) (lf 121510062301381) (lf 121510062301381)) (lf 136904835801273)) (node (node (lf 253969) (lf 112160655605788) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 8781623031379431981064) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 8781695110963702595632) (lf 53332287348821) (lf 53332287348821)) (lf 3277083)) (node (node (lf 46732801187861) (lf 112163071524928) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 828747003763834900) (lf 105015911211163) (lf 105015911211163)) (lf 1008928926708908190) (lf 3277151)) (node (node (lf 88521223348365) (lf 134702523547656) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 6493974572352735019030) (lf 14161633475) (lf 14161633475)) (lf 9076843046387410583718) (lf 119858311290970))) (node (node (node (lf 13221666949) (lf 1116994970222805016) (lf 13221666949) (lf 13221666949)) (node (lf 125355399856260) (lf 6494001586253917896712) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 7969786163542802956324) (lf 7449731147) (lf 7449731147)) (lf 16577716415)) (node (node (lf 1695883) (lf 119857237147676) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 7969660049559096819724) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 1071975470918910040) (lf 66526963769417) (lf 66526963769417)) (lf 3522869)) (node (node (lf 86871553228934) (lf 704584) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228341807) (lf 6125057704176870785044) (lf 4228341807) (lf 4228341807)) (lf 141302345490641) (lf 3424633)) (node (node (lf 6375612447) (lf 1103490773510832196) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 7305658333195195957270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 1138740))) (node (node (node (lf 79174032212100) (lf 123151745450008) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046832167) (lf 8560081958509419560968) (lf 7046832167) (lf 7046832167)) (node (lf 6510223433) (lf 855785095410728998) (lf 6510223433) (lf 6510223433)) (lf 3350935)) (node (node (lf 3288604689) (lf 15302230102) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 7969687071156861091852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275530) (lf 8560262135479863541828) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162439)) (node (node (lf 10330573011789929414664) (lf 1867980) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691389105) (lf 7305703368091958116372) (lf 106115691389105) (lf 106115691389105)) (lf 6913024035) (lf 9060122648)) (node (node (lf 14966841503) (lf 6051198663690790535176) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 7969876227838769135638) (lf 57729259986953) (lf 57729259986953)) (lf 1666396739890462770) (lf 13691347028)))) (node (node (node (node (lf 1138823) (lf 85766739034136) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079196) (lf 7231799291609604079624) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410282221763) (lf 7305649331493499338784) (lf 120410282221763) (lf 120410282221763)) (lf 2023655)) (node (node (lf 112711552868493) (lf 94568469659676) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 7453376393276635529224) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972254741) (lf 936849889374634032) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 12013707411) (lf 688180) (lf 12013707411) (lf 12013707411)) (node (lf 2031801) (lf 5903633724897170210836) (lf 2031801) (lf 2031801)) (lf 12913153249393756520526) (lf 3539285)) (node (node (lf 18143888236565) (lf 1035951066443415638) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 8191246162823429537812) (lf 5033730115) (lf 5033730115)) (lf 135805726957799) (lf 837755301926486044))) (node (node (node (lf 2483134469) (lf 5771788312) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 7305631303900850290696) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989769924) (lf 7674737335355692335136) (lf 990906280989769924) (lf 990906280989769924)) (lf 9445854496202495295672)) (node (node (lf 385031) (lf 13691486236) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 5682263784414951669772) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 936856486981271620) (lf 53332287348809) (lf 53332287348809)) (lf 3211553)) (node (node (lf 85771907383428) (lf 119859653066816) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844155546) (lf 7969687075554907602964) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332689952801) (lf 3440993)) (node (node (lf 121506840682637) (lf 1103463281961631756) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953868501719538221060) (lf 7305631311597431685142) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8121032807) (lf 136350985707640))) (node (node (node (lf 188423) (lf 5637734424) (lf 188423) (lf 188423)) (node (lf 385063) (lf 7674593206973476683784) (lf 385063) (lf 385063)) (node (lf 14027448523) (lf 936849888569327652) (lf 14027448523) (lf 14027448523)) (lf 140753998954686)) (node (node (lf 1433759) (lf 11543314484) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 6124994649384040972300) (lf 16040583343) (lf 16040583343)) (node (lf 103971162662587912732344344) (lf 7674737351848366751806) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3506487)) (node (node (lf 18143619768341) (lf 15033172040) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325103) (lf 7969732111551181389844) (lf 12819325103) (lf 12819325103)) (lf 123709890896033) (lf 3539321)) (node (node (lf 4228112407) (lf 5460866824533992112136) (lf 4228112407) (lf 4228112407)) (node (lf 126457193447558) (lf 7231916392896497319958) (lf 126457193447558) (lf 126457193447558)) (lf 16040911023) (lf 102263910219834))) (node (node (node (lf 9664798852) (lf 136347495596056) (lf 9664798852) (lf 9664798852)) (node (lf 7046733833) (lf 891813890416492552) (lf 7046733833) (lf 7046733833)) (node (lf 123709085556881) (lf 936849888703545382) (lf 123709085556881) (lf 123709085556881)) (lf 3227913)) (node (node (lf 10805715085) (lf 1867948) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 7231844329804901122060) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 8191291228506517274698) (lf 122610245066907) (lf 122610245066907)) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 126450683002964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744801) (lf 882806691967041556) (lf 141300197744801) (lf 141300197744801)) (lf 15504007363) (lf 9060286488)) (node (node (lf 53330676293661) (lf 7010429355525432049672) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 8560181045397803286550) (lf 57730333745221) (lf 57730333745221)) (lf 2023651) (lf 126452897726548))))) (node (node (node (node (node (lf 155655) (lf 126452897726550) (lf 155655) (lf 155655)) (node (lf 87046201075363972919820304) (lf 7969660047360073564168) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874249) (lf 6051252716781923729434) (lf 57729796874249) (lf 57729796874249)) (lf 1728691)) (node (node (lf 1155211) (lf 136347495612440) (lf 1155211) (lf 1155211)) (node (lf 1342097980609806346) (lf 1044936277747367944) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123159329751184) (lf 7305793449980110340134) (lf 123159329751184) (lf 123159329751184)) (lf 3244301)) (node (node (lf 14026940553) (lf 105558753935412) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856932) (lf 828753600296828940) (lf 169328347856932) (lf 169328347856932)) (lf 999920078253801626) (lf 3195211)) (node (node (lf 120407060603027) (lf 1117012562409111636) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695665) (lf 1071957876316946452) (lf 141300197695665) (lf 141300197695665)) (lf 1099005867797004484) (lf 9060401176))) (node (node (node (lf 1335435) (lf 1035913683047514136) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 8191029983444245594120) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 7674593220167616217120) (lf 981897982089117834) (lf 981897982089117834)) (lf 206716307046488)) (node (node (lf 6346382602072256233604) (lf 85766739230748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 7969903241739952013320) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 7969876242132420296752) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 12013756563) (lf 14630469684) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 7231799298206673846292) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025195727) (lf 3227993)) (node (node (lf 88521223397525) (lf 15302606938) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 8560289130689348747284) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 85771235803164))) (node (node (node (lf 10000343173) (lf 136347495333912) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 6493992579054663139336) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 7305658340891777351716) (lf 1695823) (lf 1695823)) (lf 1810621)) (node (node (lf 1187979) (lf 1035913683047972892) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 6493920523659648335884) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 999907981276201030) (lf 66526426882073) (lf 66526426882073)) (lf 3162411)) (node (node (lf 1237015) (lf 1671240) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 828750302298767380) (lf 12685107357) (lf 12685107357)) (lf 1585320401054597152) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 1103490771363348516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358017388738) (lf 6125057705276382412822) (lf 125358017388738) (lf 125358017388738)) (lf 991337) (lf 9328836660))) (node (node (node (lf 1368199) (lf 13690912792) (lf 1368199) (lf 1368199)) (node (lf 126455045701766) (lf 7969759126551875895304) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 8781695104366632828964) (lf 14966972619) (lf 14966972619)) (lf 17249018081)) (node (node (lf 1140957193) (lf 125357211877440) (lf 1140957193) (lf 1140957193)) (node (lf 532529) (lf 8559964867118130970636) (lf 532529) (lf 532529)) (node (lf 1835225) (lf 7674737355146901635140) (lf 1835225) (lf 1835225)) (lf 3440961)) (node (node (lf 48929945346057) (lf 1671252) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028272) (lf 7305658332095684329492) (lf 175926223028272) (lf 175926223028272)) (lf 9445746397716005191888) (lf 9059893259)) (node (node (lf 12819112095) (lf 7305541231908302716936) (lf 12819112095) (lf 12819112095)) (node (lf 57729259987013) (lf 936849887629803542) (lf 57729259987013) (lf 57729259987013)) (lf 7449747505) (lf 105562176667712)))) (node (node (node (node (lf 548883) (lf 136354743804024) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 5682272789415183171592) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877768) (lf 7305631313796454940698) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2023543)) (node (node (lf 1155085) (lf 1117012562409111576) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 7969849198544423469064) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 7674737338654227218470) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 126450682888244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228177943) (lf 891813890684928012) (lf 4228177943) (lf 4228177943)) (lf 14832853149) (lf 3178833)) (node (node (lf 120409073868947) (lf 1867860) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933595545776) (lf 7674728321559367811092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1099005867796758692) (lf 123154631229464))) (node (node (node (lf 1597603) (lf 102266124582936) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 7231817306008113594376) (lf 6644097059) (lf 6644097059)) (node (lf 121509793849541) (lf 7969786161343779700768) (lf 121509793849541) (lf 121509793849541)) (lf 141303956185305)) (node (node (lf 7527046286980775231620) (lf 10469408796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846773498580123788) (lf 8560226073697495678984) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 103367511432038939215151126) (lf 8560181059691454447664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162395)) (node (node (lf 29139004497941) (lf 15435874356) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 8559964871516177481748) (lf 103916399583387) (lf 103916399583387)) (lf 15101321375) (lf 3162463)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 7674539171474529533974) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394310) (lf 11543863380))) (node (node (node (lf 11074117765) (lf 1008908577555300376) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 7969732104954111623176) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 7231916400593078714404) (lf 7449747535) (lf 7449747535)) (lf 17248805055)) (node (node (lf 1695889) (lf 125354795253788) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 7305577262904345001996) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 972891881070067792) (lf 66526426865737) (lf 66526426865737)) (lf 3375413)) (node (node (lf 5838725143) (lf 688200) (lf 5838725143) (lf 5838725143)) (node (lf 864795044787617948) (lf 7674566191972782178324) (lf 864795044787617948) (lf 864795044787617948)) (lf 123710025179345) (lf 3252619)) (node (node (lf 2214846491) (lf 134703329247300) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 6494001593950499291158) (lf 47834058006599) (lf 47834058006599)) (lf 15638249700) (lf 126453166161972))) (node (node (node (lf 4899151881) (lf 1671192) (lf 4899151881) (lf 4899151881)) (node (lf 2617548809) (lf 7305703361494888349704) (lf 2617548809) (lf 2617548809)) (node (lf 16040845519) (lf 7674638259462424887334) (lf 16040845519) (lf 16040845519)) (lf 3195139)) (node (node (lf 2214731785) (lf 1671340) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 7231817308207136849932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644833497) (lf 8191291225207982391364) (lf 16644833497) (lf 16644833497)) (lf 3195205)) (node (node (lf 48930482233353) (lf 14631403610) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691421881) (lf 8560036929110215540756) (lf 106115691421881) (lf 106115691421881)) (lf 9445746397715736690848) (lf 85770966892568)) (node (node (lf 14966579355) (lf 5534689829625983565832) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 7305793441184017317910) (lf 44535120453641) (lf 44535120453641)) (lf 974931) (lf 126452897726536)))) (node (node (node (node (lf 1204357) (lf 94568469200920) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 6272568599774962565128) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175256455500754599946) (lf 891813891624452122) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 974935)) (node (node (lf 1206980094371930122) (lf 16643981336) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 837765199679471754) (lf 7969876220142187741192) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569923) (lf 8191327237512327004198) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 1812127763) (lf 119852807913524) (lf 1812127763) (lf 1812127763)) (node (lf 1573049) (lf 7969885229540465754124) (lf 1573049) (lf 1573049)) (lf 1826911) (lf 3375445)) (node (node (lf 8043618171440365453450) (lf 1035947767908483158) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602263833815416992) (lf 7453376399873705295892) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 61029808136231) (lf 94568470077468))) (node (node (node (lf 2483101701) (lf 1409048) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 6493974564656153624584) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 7305766425083811184672) (lf 114912724033677) (lf 114912724033677)) (lf 9445854497302812360920)) (node (node (lf 385041) (lf 85767544700956) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 8560289124092278980616) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 972881985465417790) (lf 48934106603593) (lf 48934106603593)) (lf 3326235)) (node (node (lf 83417800140907063963435012) (lf 105558888316992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 7231817312605183361044) (lf 102816351084699) (lf 102816351084699)) (lf 1843297) (lf 3318163)) (node (node (lf 103914654638229) (lf 1103489669972656136) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235375299) (lf 828750302432985110) (lf 15235375299) (lf 15235375299)) (lf 9076870068535266164902) (lf 123156846141536))) (node (node (node (lf 13221798021) (lf 105558753935384) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 828753600028393480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 8560081973902582349860) (lf 6375989319) (lf 6375989319)) (lf 16040845503)) (node (node (lf 1302663) (lf 9150566931048665137180) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8191020978444014092300) (lf 16040452267) (lf 16040452267)) (node (lf 53332287234073) (lf 7305793463174249873470) (lf 53332287234073) (lf 53332287234073)) (lf 3359031)) (node (node (lf 10134634630) (lf 136347495612488) (lf 10134634630) (lf 10134634630)) (node (lf 12953575611) (lf 6493992585651732906004) (lf 12953575611) (lf 12953575611)) (lf 123710025113761) (lf 3449251)) (node (node (lf 2080595991) (lf 1103496271069052996) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 7674593214670058078230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7449927727) (lf 102263910105146))) (node (node (node (lf 79174032212100) (lf 15301509144) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046750217) (lf 8781442887394336833544) (lf 7046750217) (lf 7046750217)) (node (lf 53331750363153) (lf 882806693175001126) (lf 53331750363153) (lf 53331750363153)) (lf 3514795)) (node (node (lf 5436088337) (lf 14631141466) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 6051252709085342334988) (lf 105564995960976) (lf 105564995960976)) (node (lf 1558297154224275482) (lf 7969930297422576746566) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211591)) (node (node (lf 10330573015638421438472) (lf 119852807929940) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691389089) (lf 7674638249566820237332) (lf 106115691389089) (lf 106115691389089)) (lf 15504023779) (lf 9328558104)) (node (node (lf 1318945) (lf 6124985639985762959368) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 8560172038198548529174) (lf 48933703852101) (lf 48933703852101)) (lf 2023669) (lf 123158993625184)))) (node (node (node (node (lf 1204359) (lf 112160655245336) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 7305586267904576503816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410416439491) (lf 7969732118148251156512) (lf 120410416439491) (lf 120410416439491)) (lf 2039929)) (node (node (lf 95118293049477) (lf 94568469676060) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 7674737322161552801800) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522516036) (lf 972878686393663536) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3277077)) (node (node (lf 14161191059) (lf 136347495596084) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 6124994653782087483412) (lf 16644571321) (lf 16644571321)) (lf 105784551419033653416149022) (lf 3359063)) (node (node (lf 18143888236557) (lf 1117015860944044118) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644342851) (lf 8560181044298291658772) (lf 6644342851) (lf 6644342851)) (lf 131407277777095) (lf 85771235688476))) (node (node (node (lf 4630618117) (lf 119852807651352) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 7674566185375712411656) (lf 15235080355) (lf 15235080355)) (node (lf 936861435992506508) (lf 8560181050895361425440) (lf 936861435992506508) (lf 936861435992506508)) (lf 2105589)) (node (node (lf 385055) (lf 85767679016988) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 5903624713299868942348) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 972885284000301124) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 10470203538) (lf 9150566950839874437184) (lf 10470203538) (lf 10470203538)) (node (lf 846779546229620890) (lf 8559982885914686996500) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332287299617) (lf 3490145)) (node (node (lf 103914386137229) (lf 1103489670777962516) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459205866317692932) (lf 7674566193072293806102) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7047274569) (lf 102263909990452))) (node (node (node (lf 319495) (lf 5771952152) (lf 319495) (lf 319495)) (node (lf 843815) (lf 7969741112153366380552) (lf 843815) (lf 843815)) (node (lf 14027448519) (lf 7305766427282834440228) (lf 14027448519) (lf 14027448519)) (lf 140753462083774)) (node (node (lf 1695903) (lf 11543412788) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 6493929530858903093260) (lf 1450033) (lf 1450033)) (node (lf 103972048106303450790821912) (lf 7969885257028256448574) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3359035)) (node (node (lf 13745439023113) (lf 1117015860944044104) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 8191093040436098662420) (lf 12819325087) (lf 12819325087)) (lf 141302345441489) (lf 3187075)) (node (node (lf 6375596055) (lf 5534653800828964536328) (lf 6375596055) (lf 6375596055)) (node (lf 126457663250566) (lf 7674638250666331865110) (lf 126457663250566) (lf 126457663250566)) (lf 131407076245678) (lf 1008908580441292858))) (node (node (node (lf 106507) (lf 119852807929880) (lf 106507) (lf 106507)) (node (lf 7046832137) (lf 909828288926007304) (lf 7046832137) (lf 7046832137)) (node (lf 123159329751244) (lf 972878685722574886) (lf 123159329751244) (lf 123159329751244)) (lf 3260681)) (node (node (lf 11879456909) (lf 136354744074360) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 7305631306099873546252) (lf 483379) (lf 483379)) (node (lf 122610245001371) (lf 8191327260602071187536) (lf 122610245001371) (lf 122610245001371)) (lf 3408201)) (node (node (lf 85232590831888008332066826) (lf 136347495612500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171377) (lf 891813891221798932) (lf 106115557171377) (lf 106115557171377)) (lf 15504007331) (lf 13691314200)) (node (node (lf 35736342700049) (lf 7231790284410349322248) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933166948361) (lf 7674755344256643710998) (lf 48933166948361) (lf 48933166948361)) (lf 2023635) (lf 119855827861590))))))
set_option maxRecDepth 524288 in
private def p27433 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf6045873c85d3022c1744d5b8c16356a31ec60b0c7934a63058d289a1b01a46864d2182163482210c08d084102be04380ae8157021c05545898c1a1622211c08d0845099e033826684cb019c132429781160a5a148c08b05210a4e04582928c6f182c31b407b80c601ea054c0870151029e04380a6815b021c056415580ca05522c3c60d0b0d163e306858e8b1718342c5458d8c1a163231cc60b0c71064e0448192832302240c841978112065a1eec06907b90f7e03483de9a770ebc69d4e27820e3642712c04b1a4509ae033826a9c47198c3244e2185ba36aa03ac065008a01d270fc16f040935ee0328d7a9c3b020408a819d02f9386e21b84829ba307940ac41c380ca37420e0c1c30c8e070270cc66b06923412696c5571a59385e026813a9c2b06d4026814487c307a42a9821a872b01a41f0438d872a190c1c6470d8dc61c32709c0491a39384634186af8ebe1aba131c0670056098a707c08903de38226b9c0671ae51a4e11982db1b0d0a560458294818b1a4c0624d7d808a018c6be4e0d8092348a705c10d08be038a704c10d08c2038a6cbcd97012901f6025807c9c0f0b4417b469f8e861a7a702c3650405380e37a86788ceb016c04286751bc9380635886f69bff019c2d383de9bfb0e8420b4dfb80aa04f26fcc10d1bed1c1e3b087069bef022c16580e2884b02342124df58212086a6c5c0c51b160542213c08d084d37ce03382cd01c537c61fd84789bdf033c6f6c0e105e509a603382689bd700cc04a4de9819e0bda6f2c44900b60e846f24de780b637961f783d49bc7158424346978d2e03126f0c05b02c605426efc0cb1bbb03741794ddb8cfa1c4a3b1c0dd01ae098a346c68d01891d2e3b1874b0be937661d383c89baf0d8c17b4d7f818a35fc1044d83802203146c1866e8d971cdc3654dd58232056e032815a9ba7019408c8dd08de31d3c378415780ca055a6e8c1e502a91bf637186fc9b9f0dd417b4dcd823205026cbcd9701891a3e34780c49b0b0c940628d8502f9372e01a805b01de0674038869b026d024602d80e7012201c46e4c67d0d0d36c60338db09b8f03746e2428581060a12370c7630dc1371606582f69b7303fc6dc4dc382120bda6e0c7150dc61a2a1edc06908be0e9c1ed4dbf80a605026dec0ff054a0bba6ddc2cd05ed367e04380ff054a367a3aac7550dcd23264648845123a04c445748c99b7604bc09988c89b7721ec09a88289b730a941794db7859a098a362c7470d8936d631a831c9b67019408c81569b630b346b9472b8ec61caa3aac7570ea91a5634a80c48e331d8c38c4daf85fa0c226d6c2fd060d1a6e34d87610cf536ae23180e29b2b03ec6ca415380ca07c40a94d6385fa358a364c287018a360c36446c78ebe1b1a6d4c04900f1369e0f881589b4b1afc33ec74f0cf9056603281589ac70c1c6b183288dbf1d9436f4da3860e359e6b386229b43011c69146858ec21a126cfc04f014d36763b086c89b3708541cb4d99839e067c06280931b2f1a343af86829b2b021c02280a68ceb1bf406286750d2d1a4634880c48df31d3c37c4d93874212ac1ec4d918092346a039c04700e5363e0468d8d88ba038a352c74f0d49362e352874f0d211a863af86a09aef03146bb86789b130b646c3c06704c51ad63a186b48d631d8435846f58ebe1bd26c2c6b11b071d84347470b8d6a1d0c3854d818d7608126bfcd770d75065604481949afb03ec0394d7b8232054a6bcc6bd1a731d8434d4259811a34e2128c251003209620ccc089024206626bbc75f0d1935d603382d91ae708cc1314d7180d20e9c1ee4d6f803600bc1274d11809634426b6c0890331358e6b186de9ad708f411f86089ad3026c222474d8e9a1b7a6b3c7530da31d8c3684d65847200c236bc7650dad358e3b286ce8e53052418946b98e521d9435c46ad8c32196a33bc6770d59358603784c51449357e394874d8eca1d42396c5f50e5a1d5c3a6471f8e2e1d9438f4d5d86760cf4180829285d30b5414841ff85d207fc1b6473d85a60a4a24ac48f092a0ef400886ed0ebe19b22a0c6210a8212263aa87570e7911fe23f80cf0911356e33086389ab312dc6abc48d093d355600b802d0791354e19d833f011608d416a829280f3018c03c4d15875e34526a8c08d08ca0ebc2134d4f9a9e2aac1f68aa08c7b199c31e4d4f9a8a2abc1f88a9e9a9b032c06785349a9719946a4c3490c91351e06780df0435351620183eb1549350e03483da80eb040c03a4d418df61a9e3a186a69a7f166c2d1860882b707cc0ad4d3d81aa036c0184239846e08e43044d3b80d211941ed4d3988ce109a69bc63509dd34d608181e5043134ce23780e29a63047c24d4d2f8a221102696c4611a5707a429a4d298cd218f2693c02d0285349608181e50435348e0818d1a8e5f1d7c39742238a22111210ec2230196087231dc60b0c3218ea690c5571a3f11842434d1d80c6041403b4d1b80c601da68cc109070a0bda68bc4790dea1d7c3874d15811a119421045658aca15743244d138aaa152c324454d83d2086410d866b0a9a1922687c08d0752343a688c063020e01d2687c42908ba1082686c45f07b5342e28a834d0c91342628a8648852b0b5c14a4d078bf2341628886489a07184c312432785fe0d4c193426b84760b4c13544f5892213d2140c25f0501) (q (ReplayFast.packedGroup 6 0x1e3c25788048e3f0bfc012801502760344063850b04361c7c3c787cb06121b4c38d88051efb123425d84a08e3f0bfc06980271b0e3dec18486d30cee1c6c7868789099a07ec5a881770e3e2d0a7bdc0c7002a346c3bb84cd03f62d445a189f30e3f18d413b8b52895f185c0a484bb026212bc38f84a09ef312847bbc3091eeb1b5438e4f73810e009400a8089028207027b8c0d1004a05522ccc5990c113dbe1a48087002a022c0138d4b1d9a0ac27b6c0d3018e0bda7b5c4870881372601980711b921ce2579c1a3033a2bca7b4c0d3018e0bca7b3c647072d2c0e0d08b029ecb01440554f638482090c304463f8c8618fc180860904860cfa7b0c083056e1a527afc23304c93c26784834d01513d7602f82270cd93d6e22a83a10b2e0f627acc1171b153d5e04284530d193d5613f8c829ea70b140f08690955b14ec29f8aac9ea303fc14d80aa9e9f07b419a81909e9b04247a5c1e701c53d260848f4783d2038a7a2cb8107f62df27a1c46d07bd3d0616582f29e7f117c2414f3d83ce0b3c1bc83609e77015c72d4ec59d8a0f4a79ccad502ce2aea79bc10b01fa2b4a79ac03301253cce27984169e6310141fd8bf49e5f16b41324f2d8d6a1a240494f2b83ae045c0be4f29859e0d8271cc0431c713c9e04582d501c51a6e1ff849d00e21a6c09c4f25824e35b26c5c05d1b153c8e02b8f218b0a095278fc6630cb13c761768349013a0aba78dc2b704520a1a78cc1eb0242055278bc1ed066a0b541b04f15866a0ba217cc0ff01550bc617c80cd05e13c4e1c881b90c913c4615582af037a38fa787c515014a072a786c48d096a1282785c6690c910f3608d8190827f051400b813e878f0f1c00d83cc9e1304040554f0780a23c1621883a907913c0e31b85fd0b113c0638c849e9dff06240e44efd8cd6159a77dc4b91de6128277cc21507213bde28781890a093bd62bd80309de71c6c3ad86249de319cc3884eef8ea61892776c57b0af200c2775c5ff0a053ba61a286489dcf1d541b44ee5842608340714ee386a20da2770c23505253b7e23785de9dbb19ac3244edb810e03f40714ed9802e093a76bc05101513b5621284270752088a769c05304a93b4634286f69d9f068c0494ecd8c1a0952759c0eb1d653b2e075803f0ebd3b2628981ca9d8f00e41f483d51d8b380c0384ec3994e32b41ff8ca2994f0fa41f98ca69d83142c2888193002e02a275fc04501513af61688ebb88c6177a75cc121038534a6044852d0a52038c00f81928adf07ac09081908ad315bc32085688c7b34a431e821e9d6f041403e4eb581da3ace01f80949d6306440ca81290a053abe07084829d5b01340a04eab8ac61922754c10d05e53a9e27885348b5716a42d586089d4b03740aa4ea387660ec43044d8581060b046c24ea1859e0dd47494e9f87560f2274ec1bd1d3a0e2c1c186489d3b06ec2b282f705f2038405284849d37117c1ca4e99859e04241bc82ee9d2f14dc2434e95820a01ea749c10d05ed39ce0848e729d2311343464e8f8aae0882746c5850ba53a2e1bf86489d1300cc1fd8e8780e237240494e85802e346a741c2d105dd3a0616882f29cff037410c4e7d808a346a73dc3791cf30b3c6e14e7785861a4273ac0e1090139ce1bc82f69ce307d41b04e6f8ac234da3b2c2a70ec939b61ba82cf05ed39ae16781f51c1139a60fa8d329ccf14fc23c4e6587360f4a731c057079138860f880651c4139860aa802d1a85397e1028e5d81261a1435e4e5b87560f2a699c2dd1a65396623583de9caf1a743434e559bb611e2729cda5040939461d38e4f88d6350a6e5c67d0d3a1a946e580709c9b005c03c4e4b808e01e2724c0cd01960d82723c53f040939162cf83948ecb03f43b24e438b0a390631a85d29c7f0aa43244e3d874e350a09bcd63026d36063468d809c77153c2434e39893a04e271bc19b028538be71783609c6b0e9c1ca4e338042093a718c32306c138be16e86589c5b0e6c1ea4e2b8e1e11e2705c04f01fa0aa40dd80a69bfb045c0e786830d121abc360817d04060c8c1b183609be316141284deb820210dc0554de78b0a0e9c1e54de18d960a1a6e5c139096e05426ccc10b04350eb6288821e87570eb41d586089b2f076c3464d938cc218ea6a7c0471a35351631a85d08ecb159424347618036349a3afc07f1b2d12560748d988927124c24a467588a219d23abc0f31be11d3e0428dfc8e93114c6c94747822a372a048c07f01211d162dd8d4e80ef01a403b474380d2382a3a0c1d11bc11cfe2258de68e7301fc6f54727880a3512038c05b00e105f6040817c812b01fc04a428781060a1a0bfc08102fd0606040818087ab01841ea4415810a10521e9c06107a50f6603083d887af01841eb415180ba0542049c07f0125025e03f8096882f021420b428981060a22039c06500e51b6e3ab86da8ce31d3c33847058e9e1c9a34ec74f0d391a363af868c8cdb1d7c33646eb8ebe1c12374c6eb0dd11b5637586d48e6f1d0439f47218e821c8238dc7410e351c0e3a087028e031d1c38045f58eca17d2371c6e30e711c5637187148de71b8c37947358e6e1d12377c7430e691b063a186c08cdf1d8433746738ec21bba2fac7490be9004633980108ce319c4008466f8cde0042336c66d002138a6029813a9c3b073c70e4dff88be37fa6dbc0671b6d) (ReplayFast.packedGroup 6 0x18dc3f18faa8fd71fac3f684b710051fae25a84c90fd51f8e40380d9019201a403380631156297464782f707e631bc17387e2900f3ebc40385cb18a5201e7cd84bd100d3ebe3f78c538026008412a80d901920bdc7d7826f04e622ac62947ef8b961fba7d7c0c901b20bdc0318013004209547d788ab14993ebe031826d115629c27d5c4e718823eaa7d6c26d04de29ca638ca5f18e231227d5c0db01b20324033806305ee121c5558fa9992a09cc6584c1f80ca018c5e6cbcd149e058c60f4fa784e605b45ab4fa5943205844fc4fa380ce01940318a5f1f432f640b18c289883139c0338c411ee622ac64a4f8f870a31c613c8c70988331047b9cf731f1e200c26b87ea9f1f130426287ec9ee71e343be84bd0f0d310627380db0192018c6208487155531067c784e71156019460086690026008430c827304de18dc6588c65070a095462085cb02c63dca7cfc27317c13e7630c863699673a4c6594f9b84be20327ccc06900ca018c5588a27094e2a8a7cbc1670f0d1f9e17387e69f1f139c6c9480784be201a31dc0d7019201947c78f9702ce05bc31d8bb69f2f3e3c06b80c900ca2fa40b1863b18653e3e06b80c91f1e18ee31d82209f1f3e3c03280631f2b2a0c0b28a1a9f232d1c7c889fb00ca018c7c9c15d14353e460328b471f1f018c51c4b47968e058c0b48b24968f2d1c0af8bb69f1b007c00981409f17057c5f34f8981ae03247c3c2210696086a7c2c7f902661f127c1c26d14e93c3e1a68f0e9f03143c0c481c49eff1b4418442018fda1df410087e29ef72c841e54f7982921faa7b9c25f0f213dc63248f6b8a2a0f227afc06900ce0fd413b8c8e9e23036406482f69c230d5c6d6c34307251e863cc87a09a93143c3244d1596f627e413b8b60989b1e443be83d10f0d2d26033806314ae31ac13c8c44966b09cc1378c4c8fdf097c3f74b2180d2019c58dc5770b692466034806314fa09bc62d48c58026008412a48ab81b6032424348778032361a420c67f0df60fbc1e9800500e1091630186070489204e1a2833a8fbb03b40ed81a109e6024c70887dc9023143c0e5480587360f941e94801809601e23fdcd3d07291fd623683948fe7169c7af47e181be033c11047df88620ea421047dd822a06840bf47db89fa35b23ebcd6b1b0d1f3e05380ab0f970d1c68447c989e606023e3c05d03be1a523e1c3b70c111f0627f8d148f7f04940aa43cd835e0f323dcc0530b191ed610b847d0ad91ece1a681c71d92046c6b647af88d20edc21147ad9dca1e7a3d5c7ab0f5a209409988c48f5b04bc09a88768f572104455813112311e863b78783026a1dd23ccc7ab0f3204cc3d047ab826204bc3e046b980ce099401380e2834b1ae40d247a78c3a19622f8c66b1a9117be2f785f11ef11e7e289856c8f3b079c79346c5869a029415740af80a202ba140c81102e20ca414080d3004e361c1a480d5018e021c014808b04be1b143cf82b10f3a16146c883950fe61e8e52b8c7707d231e2362c17105021b143cfc61905011b162e7879c85031e7c3f083290692021c04582af05620b7c12388150c26188c3a987590da21b146d682810f9d1e7e0b885bb0f3e1e8c3ce85c70b82204a3d1c5c70f3e170430c88128f3f18742e381710b7620543cec6690c71151628b854486530ca43d6463b8cd218ea3cdc08d010e34ba3c7c2bf0d191e2e0138d868f130354063808d010e3daa3c2c3050c111e060a081c88ee7145422043299ee20ca238dcb47166a067c56446cf8a161c6a194c7ab0ee60bfc0128015011602243d7814102660c2436786d706521eca3bdc3090daa1d743124777810e022c157477185f604bc184472985f60c2236fc34b010e022436f471f9682067c560417182e20c7238dc08d011214a428346df8a2608540e341719ee2182c33481711ee61b7c3d583850696022c78846df86963dcc10a8385010e009400a808b011205040e485150a1e0abc3da82fb0e361dec3ed87df02660c247ba86de8e371c7c38d87b88e3f36bc3d781330ee51c6e38d878102661fd238dc7810da61c6c36786d70116022419487fb0dbf1334245c48f09410ca617f832882e305c424586df0eee04d43c246df826204bc3e1448b8ee21e6c09987a282e305c4012801502763dc404580890f0a1f6c3e182ff06121b3c36b87fb0653185c0a48729062505c601280150276034c0138d87018e346c7b8808b01120ca43ce87710f360bfc18486cf0da61b5c38d817109161b7c4f781490f4d1b7e17f816302de1ca418985ef0941122e5a189f3163a0c3c1398b4906ea2d120b8c2ff0f360c2436986770ee2009400a813b018e346c0fb837702e201bc3cf4329804a005409d80d3004e361c0638d1b1ee20ca43bd87bf05f60c243698677091607dc1bb817100de1f5a0b8c17113fa0c3c4fb448b810e022436f81490fb90ca601280150276034c0138d871ee2122c19446df96362aec0cf8b1c86531c7c17f808b01121b7c18486cf06521ca40a4830f100205ec599472996420c9458d46df81121f243e3817b02922c6a194c2ff0dae1b7c194817b1002185c394471f85fe02243bb878b061205ec3678b1b16661b7c18783288917034c0138d87011a022438f85070a12145c245852905fe009400a813b01a2031c10d878f1ef60c24369871b1e1a128426687888f1f))) (q (q (ReplayFast.packedGroup 6 0x3fec10085171ffa1f9c536c0631376388a3f3c2011ff626fc3f349b787e20ff454847e78a2e3ff4034806500c626dc4dc8a6f143e12943f349b78a2e3ff403184a307ca3ffc4db8a6d0fcf192433587e69fff2d7c7114ffd8c863ed42b54ffb937e080428b806900ca018c4fc8a0113f626c44f784ab0fce036c06484871f2f19ac32483810ad526fe06d80d90192018c7c68fe5137e26c47498ffb090d26fe7c68fe501b203247cb83e9137e22ac7498ffb8be20bca7cbc20100d201945948f9717353fe625287869fcb01a47f28ff9173610145cc4ff987e60fbc5d04fe580d2018c7f28a009f2f12947cb4cdb80d2336c7f9cff307e60fbc6674ff3998a10146614cfb80d2018c7f887451fe60fac55749db93b633a42048cea93b70ffc2008cfa93ab276c1ff89d49fef0fa41fa83f319e93fc61f98ff09feb01940318a411556289429e84ab10052ab628b806900ca018c51e8aa1155a287c25288029fe701a4031874515653fc61f783f51a012db600f801316d93fbe4ec80d9197e3a2c7494ca784e6329a4eccb5f13b13ea61f983ef00ce3ea27f6c26f18c13f9e1398c869fc70b7c1398c409f9709bc6284cff8cd603641f783f3196615547888cb0996732cc67f4fb5803e004c0db813a9f5f008c00985110791336e034806314fa2a0c1f58a8099a328c4654c34503212e9e55283e5153526de0348063137626e41f289b686ff0dfc7494b9d84da29ba5c9c01f002604ea5b6c34d02852d7e01180130c1a0f2a5adcc7d07ea283666888c514192826034806707de2822100cf8d04012d6666d8ea1195128361378c5c8f6f0d343db4a0998f2101c66488c5123127c61878cdc8f073b4c13787828fdb01a40338c910fda323a3c1cc63080a31821d2c3a5080a101c67d43a599ee102467c4201840201a40318a01074a2e642038b9f1ef21db60338b67118a09bc5ac45b78046004c1e443a580c601a41008a01173a019459488ab0a9e2e6c0b38787062312dc3c1420181b6032410083ef07ea0fcc1888ba5174638ec5d3431184020c4445583e907de3f2a188c20107d20fcc1f7806706220e945b48b5b171d0e962a78b9100ce23147d7431180ce2db45c988c504de2d7a117c19f181d08060318a090b6e08bc1008f7309da281a117c06300ca27bc4fd80db00b23f9c4f981d11fd6281c2a78a051ef23ed422583ed01ee18d418883a5045e01fc042808113ba280c4f884ff0fbd0e96031806713ee036406482c5057227f46e789f8845f074406286c103a2052418f8363041108b6117822d0be90c46031806713ee01944f780590eda2024188830f00c63f8c50643118b2e0b1c34886f907b20e941d18311061a18842fa87509fd705947f4c4a70f0d3f9e2a985571fcb281c1f58a049fc7195c4fe480b8b02202a7f0c48714093f0e37d86f90d4e1a4400481508b6f14dc1008fc30b6d3f7e1f38a948b6f080423a85b701b60324031848709da2aaa7eec5770b113f6e00f80130a2a050a7c1cf8314c11c0e381875a9fb3174c2e885770b193f4e04084949f9b0d2c19045b79f7e3f4c1f983e91f9a16dc23a80db0192019c01084871faf32546768ed31fab09bc6324ed38b0a3b4a7e9c2011f8611d406d80c900d23f527e6c47501b603240348fcd1fa610247df8fd5890e33da7e9c2011f8601a410084ed19f53f361f983f508ea080406d80c909da121c68045b788ea036c0648fcd0b6e0fd47e8c487174516de23a80db019201a47e845b38b6e17f42d94fcd88ea036c06480691f9a3f462438b989f9b11d47e64fcf81ae03241104fcd87d222ac7e5cb8f00ce2da45adc8c504de2d6a4dfc023002618341e589be9f933f2420483f319913f2666283f519a53f1e6618cbd87d232f25a4cb3516913f1600f80130362050a462c5851189395e2c282a504a5303e03f803301261a0c12e868c95ff068c72b4af195e2303c0d08afe95e3068c0ce8af0854f0a9c1774fc389aa12f44044fc1814a11127dfc20109c93d660eb8f589457035c00f81930f9635b24f1c7530da20c1a4f0c9e113e627740cf89f093c327844f181a1145527860d1819d13c13ef606b80c904423b4272bc0931cae04e23b5c06300fe02143b589e5086229fa7ddc76d1b153ee67638a7c9f6f01a40318a7d07da2a1a7dac06900c6282c1f68a009f6701a4032806314520fb450f4fb180d2018c52183ed1479356e30c8d5a9f030d1c7c04fa3807201c47c8c3bf0ce619ea7c7c06314f53de60348f7907de0fec5c64f7980d2018c50083e313fd3b4603280631f213b1e1f783fb1975314e7688092983f01a4031806f0fc71724552463b87de0fb455b420189ce1fbc3348f9d1d8e3dcc3f1806700ca1df41008c531ef22f62100c7ef04023dcc0338013004218ec12a8c1f1f463e3c6244c1f84de09cc60f838518a93ebe5b5826f16b91fbe18b8d9284033b1c7b980d70192018c6c986190cc218dc3f78221040229027d5c26d149d1fbe033806314be0194512801300421fbc12a8a4f04da29cc1ba8f9b861e2a3a763c0631ee61f8c03480670046004c30c86610c6e3b1c5508a5f07c62a5c62983ca9d8f01bc637c4750f19314e2e587ef08ea3e6a5e3c4a7178d311e1cd8ec6988301a4033806314b6201e623827918d91fb6034806700c60fac2028a5a8fc7139c30c8c410cc2) (ReplayFast.packedGroup 6 0x1a47b98aa109da18d44558a9f183e31ba100c0db019208042438523045e01a4031878314fa29ec1f18a808f0708bc29187830fcf01a403187b115222a7c1fc8aa48f632ab454d83e3155d1e0e3c18d370403148c117878304020364034806500c601643f387b116da1fb45488a3d143e28042b081df153e385422689e7007e03b468c8a6f05721d7a3f6cb3f1362018c3f689ff140628ea3f6c0630fda15847c689f28fdb0f8c22b853701b2018c02c89fd164e28fc0ef84ab1c2a27a468c8a710fda01fc15c80eb0d2d2db63d88523045e1e0c034806314fa29ec51c83e30ac22a023d8c7e70a6e148c1178783040201a403181d50f6226d44fd8a7d14f6115c1f18a810ab22db45bd89e516ae06fc5c94b7b8d16018c02c801f00fe03a401f8697058a0afc53c8a630126066c0cf8b759e9e28b25b6c06300d229f40328a1b0956115c3f647b18a4601a403187b11f1a28025abc55f0c911ec63c1822f0a461ec459fc01f00261564289813b13f92c9e0328063143a0f8c5114aad87da3f7a3d8c22f0a461e0c4d882010f62388a4fec0631ef228124d8c063003e004c0a089b08f63019403189fd0f6227bc5148b930c6a3f324fec06307ce3e344ff47b18956018c4fe87b10c8e191400980210c6a093c2f8831893fb12ac4fe80630f63282c5b687b093832ca474947e78a46019c0318f8d13ed148e03480670a461f9c7c68b668fcf148c3c180690fce2ab42ac855f13822dfc4e886491726004c010834d049e24624e0c55901b201a47c68b3f13822ca45934b3f9d262c9e1398b74955b22ac3f3c7e707f6148c0348f8d1731280e7da8eaa93fb18d47ec48098ac222aa3f3c523045e1e0c03487e719ce101c0348cbb1b6a33aa3f3c0db0192121c034822f0a46019c64382770fcd1fae2bb85868fcf08bc291806900ca2fbc3c185611872058c2388cbb096633ac20586350e021e543ac86268a4701bc291476d85721252291c2010f0608bc1f483ef07ea148c3b6877989561e1a3bac51f0dc61aa23b6c4b301b60324032801f00262f8c4e18bf3164e2fdc31a8795090e189c288855f0ea61b4409d87751b5e1de41a386488a470fbc1f4822f0402036c064806500de1e1c255848317e508be01180130792007c0098141045d1046032806303aa077c508422f84021db422b87e716be1e0c28b80d901ae032403380590fd627f42888aad03be104429183f517462dbc21484370ac2157c56c8b530c9208bc139830f167e2dec5c5832d16520bd47878eb08a4712ac0ef853708ae019c0318059140a27dc50584290b26280c3a486fb0dde148a208c2010eda1e0c3f387eb13fa2ab425583bb096616ec31a8b5708221c043ac862710112d5e3c187e716ae27f25c4c273158d2d5e5af85110c6a2d6c2e9858516ae019c5aac27304f22d525abc06716c22cae1378b56955b14445af80d900ca2cac2af8649155a0dfc5914aad80ca018c4f7806704e62c7a4fec7eb0eda1f9c3c189fd07ea34dc5564b5b9e222ca61c38e8a955b036c0648fd093fb018c06d80c91fc11fae3b687e700c60fbc1f68a0b0fd6018c2c289f500c6019c4fb806513de09b418789f9155a27f23f5c76d07de1f9c1f68063141639043c1476d80d21fac7c68b9900d2018c5008407173e01a4031876d14012ab61ba8f108fd71e0c10088ab1f1a15640348b5f0abe19242b0802300262d343f583c89413035c00f8d6d068e064a3f5c06300d228040328b2902c603bc0ef806716ce14dc28b80d700b210a421b8b97159e114c019822f16721fac758819b1cbd1fae03480651652019c5b3832d061e2e22117c0ef045d1f9e5af87830402036c064806900ca008c00987e70fd60f24214843714122dfc5f28cc1161e077c229848700c601a453e80e700ce31e402c85610abe30c43248fc5045e305a3ffc50709e61ffa504cf8d0fd61e0c10080db0192019459284ab090e15847688786937f27ec5bf83ef17011fae03180670fd626fc5ad8a80937f1fac0098063003e0fbc0a089fa8ff31aa43f6c6e30a451fae0348cc300c601a45048a7c8fcf01a43f587e71f1a2dfa3f5c0631f1a27ea3f3c02300260f2428a8435003e0fbc0a18b808f071f9c011801f00261e0c288851307921fac0a187ec8fd7007c009814300d2018c3f58a0107fe2e323f5c3f307ca27fa3c1c7830fce036c0648481086a1fac7b987ed80d2018c5038b9b07d22e423f5c7e70f06036c0648fdb09011e0e3f3820100d200847f289bf1da63ea455687ed074a1fac67b83fb0f0633a23f5c06900ca1fac2028bf9094a1fe27d4c9bf1da63ea43f584a30ff13ea667d806700423fd41f483ef1fad3b4e06b80c90372086a4dfc01f0026144c09d47e78402019c0318021137e1f9c66d8fe51f523ffc67d8ffb14e62aac52f83e3152e3b4c7d54ffb9ffe33ec28b84a31ff63dca7ffc06900c61d1428b8065153e2a8450f8aa50a7212944018ffb8ace18c440484db0f0d3ea60348fa90fda3fec2028ffd84e632aa7fdc0690fda09cc65647e784023fec4df87e711560fa41f990011ffa09cc5bc4ffd8a2e3ff47ff8ca6a003145c0338b6b2002322a7fdc2010fce22ac28b806900ce3fec6488b6707fe3ff47ff8c869ff708044df87e71156145c0348ffb16ea3b0c800cffd1ffd3fee13987e6993f09cc64f47e79156)) (q (ReplayFast.packedGroup 6 0x3e5c3cb47dd9cde27523e7c06900ce1f723cbc3ad00d2019c3cb8ec30f9e1f761398c908f9f01a403383ff1fcd1e5e2b08fce8f231e441fd840119f11e46673840719d51d6615187508beb17d420283ff19cd17d667483fb19ed0eb61c28f108623035c064851507590bbe06b80c91f9e08642ad8563054f06ec324422f845a01a41178c31054e30b40348065177a019c612826f061e09dc60e8c37187e23147508c3907f630f2153c22d045e019c0348273184908be11782a7045a01a403382ef045a01a403383fb080e10341888273190e2314649431180d2328c4628cae854f0a9c1008069025a036403383110bea274463c87e30a263b2448c8edd1b7917d62fa8375062d17d611685f507f6101c18887910eb21e5a3c8c06900ce008c00989cb0f22321a3cbc06900ca008c00989c517de1e467b58b5a8eb301a4187826f19ae33844628c5e8beb08bc034806700ca330c6478bf91e220dd44f84311862208b410081690edd0bbe7fe8c8e854f08bc116820100d2032400986430c8a191c153856d05de1d640cd819d0f220fec2fa8af1014e0aa460b8b5b08191e460348b150f06306a3acc22d040205a43b7834b069a036406487908beb01a4011801314121e0c27f875916250bbe11786470c860a9c2b6822d040205a409680d70046007c009808f03461dbc1a381c11ada13fc69787dd07f60f240d180ef00d2019c0328059190e2fbc67281d10892303a153c22f045a08040b48035054e023c0d185f50f9e11d40338069191e1e5c1398751054632aa153c22f0fc60bbc100812d00d20a9c0e08af1162a103e23a87a8854f191c3228643045a103c2068b29054d1e5e03480671fda323a177c22d00d2019c3c1879716120bbc1398b0c85df019c0348b090c8e191406c80c916520bbc13782a316091f8e117822d040205a40348c6f19851e5e10081a30f0617d41168169006a035c00f87cf08ea1f740c883450f2d1f760338069191e0364064834d069609cc1778caa8f9f07440778e5e8f230bbc3a8840c8beb0804034806517f22b8c23a85f48f07035c064801f002606cc65480a68beb068c3db87a8845f036c064806900ca08bc0e881cf03aa2eb45fd85f5141214a424345f5845e0744032806903aa2fec4e28d13115508be06d80c9045e121a256c11304b619c2153c0d901920a9a206cfe300d21e0a117c22d040205a409680c9002612b435f840d045e17d4784876f01b20324034801300423c3c179824f0f2117d6117816901de00d4034806700ca17d45ea89cb0226372c3dd8c908beb08bc0b4812d01b60324139826f0bea1eec3b7848301b203240348f0f086e0bcc76147bb8ab22d5a2fac0690026008476689c6881b08b41008169025a103476483110edd1036116820101de00d435e8685081a024c2fa47919fc61e0e7e58c408ea3004c719470196520bba2fac6470c8a01a406c8067161e2c2413989c11619103606c80d7019201a4033801f0336068c5788b09032209cc1a18345081912b629b822d040205a40778311040910361778b0c86230804117c19b0f4108b603480630402036406489b914fa08b41888aa1081a28f411784ad153e15642fa80e901ea279c5378b5716520a9a2fac5590a6e018c0348065143e05744dc870116ad12b629b806300d2019450f81d1022605740a886a50d7e1aa437189b901ae032400f80f7040a1c040cd81a3033a279c51881931d8213c432485511546113428f44a9834603a4049440d881a3f3c031806900ca287c1bb875115151036034806306222a842b08065143e154c55181df08190c46034806300ca287c0b08786845b0804031806900ca287c0338a5b14fa08bc1888a9f045a2a840b08727098612dc1fb8a911f5e12a42b884ad0bea0c3c54547599a5e0f223a8c067061e296a2fac38100c601a406c80d70bea28c41b0806300d2019450f8113137203240098323068a1f3c4f3803b03423cac09c86318d3a1aca2fac0d7003e06ac1968190895b3ebc034806313721922254c6310f2908b6031806900ca287c0a4822c881b018c0348a9f0aa62a8c22685630ab6019c52d89b901b2035c0648059004219241c08219033606ec1a3834d13ce0a4403f803b01da024c532839f8f1e1a0a116c4b300c601a41888a9f045e019450f8a7d0046004c3ac85531546077c25684a9089a08b431a862d154a1f9c1e58b210b7e1e42116c22d0f290c361c08320845b1d9c206806300d22a7c1008065143e044c0338a5b14fa036402c804307f2188468c875114de08b415c80f90d2219c4186839f0be91d66031806906222a7c117853714fa080451e80f70e02018c03489b909d61dfc3338d048e07010c3ee470180c601a40328a1f03a2019c52d80d901ae1c0410286bd0d620c3c545836f06c20c8c1968e1d14611c0603480630346279c06b80c900d2018c00f80130336067466880a689db068c72f440f8026008471f824e86230c4403480630fc50c46100806300d2019450f822f09da28f40ae840f06222a82291c03b01d22bfa207c5bb00c601a42388a7d0966103c38087590c4e018c03486350abe032406d84830a22019450f806714b626e41878a8b0c92036406b836f06c20d143dd44ed80c601a40328a1f0aae158455184a5154108be0318069045e29f2206c5c50c421c0c206422f80c6) (ReplayFast.packedGroup 6 0x8040af806d0ef20e7c2b88477075a32c223bc06704e632521cfc22d04e633fa188c25d0402053c0af822d0ef20c442a5855507d20fcc033839f045a0974100814f02be11dc3bc831107e60fa44ec80d900ce1034689855d0ed630a47498273185d1dae0af876b0a5228223b5c12d03821dbc2dbc1a3033a2bd22aec34b0f410c4611683f307d227640368cf31f5e3e5c188447784ba08b40a783f307d22764100815f00da15742ab8f970f0e12ac188439f99163fbc6534311845a0fbc1f980d900ce325c1398cb284bb036c0648487045a053c1f783f307d233b40338c9519f623147ea414f8402053c11681611fd1053e116825d029e0f3c3c3414f84ba018c100814f0ece29040338a5f00da08b41878a8f0622018c1168aab07c611d454b878d1f5e198c2b8431183a2019c0318a5f0226036c06480591d4229cc15c80f5018a362c36084ab1f32121c06c80d70192018c29b8205033606746948a32829f018c116839f15560f8c54b814f1f5e019c52f830f151e198c2b3865708ee0c445394477875a01b2188c0630bce2ad20a7c06d045a0e7c23b8201022609740318aab089616dc06d80d901ae032402c821f03361dac3d28a8f06220d84191814f018a362c35a84ab1f323cac69581891465053e031839f1556053c23a880288ef019c0318a5f01b20ae468c8a728623018c4dd847701f21fdc539831116b51e960318067061e297a3b5c07f010227ac0d48a328b6f019c0318a5f06ee3e6a1cfc25d045a036c064848700c6155c3bc8ab084bb018c116820101ae03240ae8a4104ba2a5c1f18aab073e08842ab8ab109563e121cfc7dd11550976031820102ba29044dd806d01ae0324011801304ba086c1108f8907123dc212ec20100da018c0ae8a4113763ebc12e83890702192212ecfaf045a018c100806d02ba290412e8aab01ae032410c8a6d0336112c031811301b2035c02c8021037606ac1a6834713d628cc14880ed03ae299c6c28361151d097603189bb01ae03243f68aa711563ebc2ab856515623e5c255821903561ffc519406d8402018c036825d073e057c0b08a82873f0974116806500c6286c1f98be884bb0804096806d1da2018c116806504ba286c1f788091f150976100812d00da3b44116806302be0e7c12e84ab150a154c7df439f80c60804096806d1da208b47c783e310122a0212ec5b700c601b4100815f136a04b4768822d01ae03244048a81089609747de82191f5e158c2a98a8503be1dac324819b00ce018c52b80d900b200840dd834d068e279414880ed01260e7c531425d8046004c3d2825d07911e960368201025a3b4410a87a5025e1f1212ec06d040204b476880d70192086c28a806700c601b4100815f14ae26d40968ed11f12097432445b780ce018c036820102be295c4da812d1da2035c064803b008601044f28a7b14921e5c70586490ac6088412ec37d061e29e2036c22d040201940318013004201b450d81130f9e2a041f1844b1f6e29ec12e81df0956202c53585b7007601044f28e57149116de2db89b100c601b410080651436044c3e78a81045a0f8c53d880d0d461a147db806714ae01644628a49044e19bc1d08a7f0862279407680948b6f018c03687cf150208b41f185b714f526c60368063045a1f3c54083e30ed629ea405c06300ca286c0338a57057203e47dd425d84ba01b4031822d0f9e2a041f18a7b1f6e336c542855308ea018c54280651436019c52b8069061e202c53c480d84ba01b4031822d0f9e2a041f18a7b1f6e336c10080651436044c0338a5700d20c3c53c822f150a154c23a880b8cae19545448597101a202c2dc425d80da018c3e78a81045a112c10080651436044c06c80d70192016451c876703a203dc23a878d13621a940a884ab150a097406286c1040a066c0ce8d2914590976031806704ba295a4d8c06300ca286c0e8806714ae016400f86bf0d22081416282bf0336067453c8b7514c51f3e06d80c9090e1f3c036822d00c615842ab8a83150a128c3c347cf80c601940368a1b045a28e47f58787150612ac2a78a84881b036c0648e1a80db01b420647978046004c21d83c8881b08b41fa83ef00d2019c2068fc7141a31f2206c22d07d20fcc06d80d90192019c2068cbf139e31dc1398c9905e63a4c24385590be1103620685f5118a2d222facb5f01b603640648e930906121c17984350be1103611683f501b603242068ccd095b10a4241440d845a0fd41008067190601945f580691f9200d402c808508a20e844048c3503a212b412e8690845f077c2558150845b036c0648069045a08bc20685f50f2e3b1c3e747978bea08b4034840d045e036c06487971992101c3e7cde319851e5e034840d045a019c63c8013004209bc7908c5a8beb08b4100806500d210345f2815f045e3fcc66288ab0aae3fe4663440d845e08b403483ad0bea1e5c2068cad081232bc034806718da09bc4628c50881b1e5c2fa822f045a01a4033840d0f9e102448cc27319251fb601180130fcf10a41e4440d875a10323cbc5f5045a08bc1d688090f2e1036462840c8fc7035c06480130432086c053855b0be11e5e1d6806900ce1e5c6498273195d1e5e2038f5e8beb08bc11680690bea276c40487908beb08b4034822f0f2e36d42fa47dd842a1e823cbc8ab0aae157403487dd1012)))) (q (q (q (ReplayFast.packedGroup 6 0x12ec26083bd1de211e206bc4bb0982131c4c6406d843617c410c401380f601e4067801b1a850046032801300ce0044116806d07e62f641f78c0107d22fd42fa8f9e80db01940318067144a28541f583e507e2288c50e8a290bea2864462805984da284a009c06500c60044036822d062201640098a111012288c69b8fb28027036c0648023002606ec1f483ef065e035c06480650a2a053c10d8bbe829f01944048435177501661888065002201b4116820100ce05f401a83e907de0fd41b782a1073e0164455832c80b30dbc032806700b219042868a2b029e10d42158bd317ee2b845d58bf10a9601fc228876d17b9053e0338065029e2f5c6018ae5175e10bc462807f095204545ff87cf17950e7e150832f0f2e10e40a7432f81b6032424383e906de0fbc0328067065b2f5c5ad827317bd0a8606d80c90046004c0dd417d8622004411680db0192008c009817d037712041e4814e82fb0804008806500c606ec4ef81a303ee05f4188812d01b6032412e840f090e288a12ec515039506ee031801100ca26cc188806d045a22ac0a78a230f2e2d6c2f58a1882fb0c44008822d01b603240be83bb07d2121c593417d86223e240328063002208b410080db01b2032403380590042097450a8a11054228740dd8a230902103421489df144200ec0d18451074212a434186af0dd6105c2788a09141e04540e7849502fa0afc1918297142d06ee031801100ca019c50a806d045a08042258fb308ea03dc4628a130082089c1968a1905720cbc4ef87830376283c1a6819d0f510cbe23a820103461edc207432d8c8e19145ad425d80ca019c1f783f5115609740a74311802201b4116820106220cbc1f4832d0f760dbe0328b5f13850cb62a7856101b2035c032839f06de073c0e981d517620cb45f6436f80ca036406b8bc303b607845d48bb9065b0cb41b78360873f0fd42b0806500ce0e7c5d98bc50a9609cc5da439f87ea0fa40338065073e0eb45e98bf70a9609cc5ee43ad80ca019c2068ae715ba152c1398ade873f05a407780350a6e13b2197c3110a9e15840328063002208b410089b31422289c20887bb073e0cbc4ef439f88ae019403180c9002610347848783143a10b4507839b144204540ce84f3082e1c2c0bf432f80ca018c008831113661eec2b0854f144e104450885590a6e080401d80e903460cbc1a687991cbd0cbe031801100ca019c50a89b300da03640648751142609b43808a1883770a84064806500c6016400987830156029c5078431037604545108a110742073c6c142a181b201940318021010601fc0408a1713be283c150832f05210c46032801100c60c44511806d045a053c7d98faf16be019403188c514260e7c5ad8a18873f018c032806704da2852188c22d0022053c032806707de0fd412ecc0317ae23141378bca829f019459383e907de2fca008c39f029e01b4116849f07d20fbc1fa8011062233c431a825d00ce322413984ef194a33bc2a48632873f3efc0a74311829e20240a78fbf0402127c0af822d07ea0fa4008814f022601b406c80670a6e157c2a78559075a03bc2778c8d04e60e7c18844ef8402127c0af877904590eb60338c231876152c1d6449f8022053c100806d045a127c0ae84ef09d515560d480a889df018c31a87b108e220242aa83e71475127e0a78fbf0022053c036822d00c6127c3ca86350f621e1c2a784ab15320f9c55b449f829e187c2754011829e01b46da8010861b123c24f40118022053c036822d040213bc186815f0046004c1e5863b164218b4275463b80ce018c2aa863b0b2629744048a348c771ff409987cc8aab018c5578809148513be100815d061b053c036822d0046004c186862d1ef63132186c4eb029d0bbe3a9848f1e01004610082ef02ba1dfc10082ef02ba11d43c68faf0ece03dc0e8822d07da0fbc5af806d01b2019c0318389061a27b45308431155213bc53a8011165201046de8a5089df057415c8554802308b41d0806307de0fb40338a61040205740e880f708ea0e244f687670896044c03680d900b229d45948dbd14a2089c008870d08290e2601d84ec861b053c6da806c85df08b41f7814f00da0bbc1868d371f610c3606b80c90046004c10d8f8907120f245af8d0885df13bc11683ed07de2d7c0a7806d00c63ebc31d8563061a27b43f1821505dd0c365af8635061a192231dc3ef1b6a3ec2277c22d029e0804277806c87130e247e7463396520c82277c03b1b6a2d7c1f78023011e1f1400983c9085e13bc076807f07da112c06c80d70192019c031805900423ec453085630aa6341431d838103be08640cd834d068e024c14886830f1e29a2277c4ef0c6a18cc7d88f890c911f160118013079211c406b80c90f8a34bc28a84ef043618d47d847cf8d060e847ae47c58046004c22083c88aab03dc0e8811300b215543d2c2e704111e8627f81928edf1eec243476b83a203d46c5455d849e16322aac6bf0d761a9434683cf02a1152e06d80d9019218d474984870ba60bcc2ac84778c1a17c21d6c27318550c460e8811306221a9435f82050412068c1b18e9316150e7e29b81d101de03640648013081a0c4435286bf040a0824137819b06c6029c17b89cd1c7e313a188c22f061e2d6212ecb5f13ad053e12e822d029e0fbc1f983e9062233b47d78067192a) (ReplayFast.packedGroup 6 0x28ce3098a3295cb0314377851e956b19843f18a0f0a692a162dd8780938b0bec4e24a7582be2f82516c2d70d59285e36886aa941f1984356846f0fc5276e2338534933f3a8c1ca48618b0e015c12744bd897a2524260885c8f731ee44a984bb10c12636237853492bf04940ab488188ea01bc555480d88ce1092401cd390ded1ee625b84d1110112f625e84d710e10046008866114ea23ba3c0c3171ab51df6015802f093519360998a0e8c7f119c211436f89a628b219fc5770b15004600888ee851f184c779830c8487006401783c88143145405088028047145400d80a1078a2032008ca750a2a0d1c00881890046193c19d833d0c0e1814181808b0a1218fc05083c50f720722011c7810ea1004653a85150c1a008c1e183c5002234c43c487f106020cfc147802b04860dbc2e84011802229d43328318851f0d1c180833f067219344af4011804629d4332828f1f7a00443be428f868e0f0c1e2851513b629d406b84e506020cfc015895f0c9a0a3c5f48ab5196d257e015849b15091326180833881af257c26484d910fa035c4bf495f931a285c4af498d92f22634261894a81b3042c53340238a2a008c06c495f92be12dc4cf484197d231fc1878cb68abb31fc64f8a828047032401140d98aba0362147cf1902aa03746ae40d994ea14541a3880d051e021c05086010c9a036419c428f8a2a2034572808701422a1419f402381b6008c243843c81b3210406c828f067d2b961a386030c0e126c2c681851aa51576017801b0af21572571c46708d21c2a2e2c5c512212b8619d833d01160c0256fc08901160cf255bc46f1a55136626c84bf09aa217a55ac351061e0ce41508c7e867f0d1c1808031030a0cfa558cab1098e136c4a94ab190c2130c440430186020c0c01849db8112021c0e4480d93b6110a325c2d70cb518fe0c4834714ea1074325864f0c7e20346ae4aad81c214d209cc1391af20812554c66506ae1972542c60d060215ec304421184220e4a53fc5b50b6229e62368d4294eb18343e54a71848e368a506c1350e510dbe30e836e8e171984506455f8686157c332870a8aff15fc3044a6d80de05da19fc33f06760b541494a6998fa09cc540484190820a4a1b6c2df06d9299e28a8d6894cb04cc25048418af62102531cd870b6928fe02b83ca94670bec3a58eee945b04cc3124a2b8036346a513c0fd014d1c2e1ab870a944709b4561418d831a0d7c28285ff0cb928860fb8ee2938f163c2c483c51de926264e389889173133c26588b88f030d1c28689e5083606243a285050c06181c6a9833b0b1a0b5421883c50526071c3c080210f391b5636a8f0c943b139c31b4a178972133c4a9481d826620724efc9df1a051e0604d8780941f3ddc31d436d83ee0db2506c6190cb10c1e17d83068e8b143c1a387448f870ed43e14a09868622aa501c4b90996266a4fec46901c527c62ff850493db132c09a862493d3013c05449e7897e22fa312c5ef0c49279624c818f0a09278e22e84228e171c2c32e48cd897223324efc2fb13c5276e213845d088927666af84f893af0d2445549d58cc21f8a3f8c0110fe127467ec858e939f0b2c14b49b581ba037c4da49cd805a006c0a049c582660c22011c0231389272e30586670c91271e25f897a938b036c21349c38cc61e9a4ddc6650cb126e623482d71369090e12182350b1126d614b802f084d26ce0f581210325189631287db8ea61b4438c87da8abf0d5c2af49b18b9615dc4d847eb8b961faa4d8c61b0b5d1f767a289fa899b05246b04411899a1f721d2c3a50821206e09a813310351d563aa862290171234405496380360952462c5f70c91157e332855e9157182c78544898912189a420c2350b19203606c8030901704d43088efa8dab1c7436a872890130f14126858c900f078c0714803878a11123ffc2cb05ed1ff67ba830a8fef08ec16982968abf197c32e861d0abd1fb606680cb052e00ac0c847e38c3219720a1c11b0285132626484cb096a255a3eec4c9096a217a10fc1e3043d1f6e25085f306111ece28987b28f9f07646c2438981d20e223e6c0f310811f2602f8f528f8b03bc70f467581e619d2276c47109d90fc604383f08f6f00f404a47b187ea2ab23d4cff713b51e660ed87c88f2f03b40494795859e3d32257c48d095d1e3e0768e888e9f11443a7474980c21d223a3c1690e8d1e3601980908ea3143c3a8432d88920cb23c3c1ef0f4112a601d84a88f0714547e0477f85b63cba3bcc1011e1101de08280768edb039c39c440d83de10323b3c6611f391ab633086ac8ea30624283474583121414303833e8e7b11bc16b80e28e4f11a432c470b8c020ce2380c2150f3d18ee0998f7c8c670b34134462d8056005c12a45f58466099a2dbc6050b69157e23482d70bbd152e331865c89df16dc5818c1289db0fbc3c843a5874a1d1224fc10505ed125619f82991aa510461d28aaf0e4e2aca1d2cff10749103e2e485c712c5103609487da87e3018c07d8d32875b03ec75f439f81da113c3af436f8c120eac197c57f00610cb61ce84168623167c3fa42a184761cf214ec58500ae094c2e9829d0c5e1eec324843508fd08b640382731f950806081807a83771684134417d80a2029a0a7c3f7007e03b4225839b029e201437b86f90ce61c4c1de84cd08f1053e1fb803f01da)) (q (ReplayFast.packedGroup 6 0x2bde2038401171d2bc613b827f16c1007600e80d50052350a531c6010c0a16ba3c8c5bb07ea1e4238fc71f1661205657b8c0703422d02407c27704fe09f462145b583422be200ec80f0b7600742da8f69102a0a041ab8e00902b3db42da47bd95e22cca2dac8150b6a298c6f583570f7937ae043808b1bd51ef62dd87810f79298e06980d105020d822dac80f01a6009c2dd8d870b69205640a880f01a6009c2dd86191c0615dc5314e038d5a035406985de803b031c00e80d101aa034c3c585b58aee18742da4deb868a0aba2dbc6010b6d372e0cf8204950b022c0448dea901f372c542880e9c03022c044834506792a1604580890b76356c54281711bd70d0c19e4dcb9b9616ec6ad880e9b970c5c1ab81708e931d2470087989b8300bc01683048aff18742bf4dbd868a36f414684c89b7b00c40c78ae09b5f106c29385029b4b13fc6954d678c26359c1834da38dea1c8a6c6ce03189d335e216810119ad361610a856a99731a142544c738a6e1212630c6f50dd930d621b8ed697db07745c548b181e61d02438c61317d920f646581331161208e41e8823026a21c25f5c043186913ee6418beb061e32e21dac3b509f6109a526ca4d07e6318262bc2d90fad2f8e2378be2867707bc19d4c4b8c1a0a9a528cc4b1f062942625cc4b04e609bc62b4c4b989609e46394a1f80b601740308a1e9b0714f41034d7f80b603c415b80c49ad31c2c73586ac8a83184428c85408273044c0e881389abf142c28981929817191c1574bc1808a2f02147c4cb051d2bb66af8c0b15d9358608d811f0a09357e0d18aec95d7068c0ce8aea9abb129c3e64d5383a603dc34b4d3d8bbe11bc32e4d3785ae0a5a606c45f07bd2d0e3328be10cb92bf62b3810b0ad52bbe57781a1033a2bf2577caef03463032599cb33159d2bee57d8ac2967b2b5459e819f16a12ce659b819f16952cce5a6819f16712bee599819f16852bb657d819d15d934ce01681549817068460549ad8b8e17044d6478b8f16038a694c03700e133fe7ca816f02c62fa267dc11702a133ce08b817e99df0d2c0e34ceb9ec60a42672cba307de2e7a670c23b0b42099266dc58504ad335e22e848299ab0aec6bf4cd1806601c2667c0cb01be120a666c1ef03212ef60f9815896472c8c5de89f8962700bc0168b1299970574564403d833e00f404946f38de61a2a664c10700f50ee6024858704a90ce61dc8338998f199c2b84cc581ee391a660c5770b96162265fc23b05a6361a092cc9704d204947524cbb82b2055c0658e84996f11941d7839499670fac7334cad875218fa655c45b0bb132a628585290a09329e16d8268994b04cc7bf425780ae095a398c51f02fe1ac43984ca383c602240858d8c993f078c0c842a7837a0a9a64bcd6b04cd2eee01a8115033a03bc0bf8bbb00e132360ef84a51715201622b880498df112c253880498bf040c2b84c4f88a20e841e94c4d822a073c0bf47c58a7607543e24c4182421e1a61ec0a90036108a34dc0350d3530de1be83730c9130d61cd83e5093a0ef2591c16902c62c8a37fc7190dfd30c66d78f751e19157e2af8502985f03bc1018da500e130b61f48cf09857057c0ae8a428f9b05743e64b03814a2c0a380c66b0e010fc60fa83f08f6f03ac3db47e38cc21f8a4abc50f12ad30a60b08dca98470d2c7894c1f82023a7260ec05d1f85306e1378fa68f9b07445c5474187f600e4038400382c61f341f786a70e82003c0018ec4982f0bb417580e297bf198c2858bde8fc7186432c82dd0fc5304e6aa8b0e981f18742ee865a97ff3af432f4bfb80aa0f225fac52f0ad9192e32d82d70c960cf4093819297e3085c5f04bed9dce188a3bdc12f0ef52f9620d850297c70b447a44be186b60d640714bdf8a5215b25eecb831506057c5f44bcb811202342844b598f522a5c5ac8ab2978717fc300812a978303ec0554bbf8b1e16242bc83c8977b05a40ae8a1897771ac433d4bb9869608547644bb18af6092c2c44baf83c635b25d6c1cb038e046c6df4bab83ce07025a3cb4714723e4c4fd4ba98c86072a5c8c08d17210cee0fa833a92af061c4ab4b9b80ae161a3cbc03f0f2d2186302823710c12e5e0f68d6c972700ac76c4b91875200c25bdcb7b16a2281c0b18b2c9717044c0a84b7b948228940b48bc0948305740af8a4096eb0b5414b43b98c0e18141dc4b6d85b209925afc4ab1eb12d661f38aa092ff143c24c818712fe18fc284497f8a1e25fc2828423030e34f25abc1830a092cd62ff8a7e956300d40384a87950e292459a8c4489b313645584b49824a182258ac0511bd52a1e5438b14967f11842404b2785b60992590cccf199631fc65b8cc51506335460c82c70b2e076433a4a8784f209b452b4773950e32841398c82897b02943b94411882212f258acc6b166a29aa589c30507552c3e02a8140961b144c4e54b0b823a047c3044b05862e18e24a8c95118d609dc5354b038a2a110a4bfc50f0a051ece77280e301321eca4abc4990a09254613a827f14ad221e24b842290cb221c43284d10976255a20ccd2f1daa106412c44cf899e136c438488792fe21f4262895090cb219425b8886911f261c4cc84bb111d2bfe2b385710a5a3b921dcc3b90601192e1ae864b067115f623e847b01c50cbe2be832e8023004447e4af59b8211e2573c6eb0d05) (ReplayFast.packedGroup 6 0x30741e941479d2e051c1bf8ad312a62b3c06f83fb1a31051e1bf8ad302962b0c0a3844d15ae07cc0fa8ef4828f3a5c0a58ac3028e020455e81eb03da3bd20a3c14b1586375c77d8abf06fe2b4c1da8953159e052c56180df028e2b6c2cf8e35159a08fc1628acb03ea36d456b87410a7a395211fc0df12a62b3c0a38adb0b3e38d4566837f15a60ed40a58ac300be0734348867d0e822b246a2823e828f0dfc56983b512a62b3c0a58ac300be073406f8147058e1a4433e87411a313bee0a58ac303ca079c77acecd15750ed607980f707693bbe1008abe9c87097c5614dd784ee2b624a9c14b15863bbc55d81f115960b140e681eb157a02041bf8ad303ca2afc07b805f1bae27741f7844b0d221be44a98ef507aa09bc13b839b15822b2456c8e4315993bd67778abb02962b0c0f881f30b22164c56c89d50ba13bc61f18e6492a70dfc5698eef1576079455f81f315ae14f456a856907d6128c4a94eef82962b0c77784ab15ae07d47664eef86fe2b4c7778abf089603dc0018e969ddf052c56181e71d993b1613a8ac29c33037c06580dd05e63a4c2438e19199d0dfe1bf8e9793ba375e065807a86ff052c561837f15962b247508b8886ff375c56c814b1586073406f80cb01ba0b147628abb03d607cc0f28abd15ae2afc04080ef06fe3bbc5638ef11dea1aec74b4ef582962b0c02f81cd1eae1a34568845b08ae2b6c5678ef3875e0c42778c3631d253bbe0a58ee384e62b0a74bce9704110dfe0a58ac3137a08fc5648b8901be032c24380dd06fe1eea762c14b1cdf0c3c5614dd7829609dc5614db583ce07c455f81631575346671e8acc8feb3d8c14b476381ea03c41dacabf040227720a5c0cb01ba361c00c82330296346c4ee8147076a2b6a0a5c0dd1b0e00640658d1b029519be22c8ada8297277406580dd1b0e08cc5608279158e0bdc4ee8ac904f22b1c1c2837502962afa1dacac104fa0ed456c457f9b0e2b0a0a3c147047f2b5479c816f03ca2afa0a3c14715b236d4564414781ba09dc56181471dc62aea0a3c163157e2b240a3823f1e710e1e25583d6847f037c06580dd1a322b1c2f38de315a5052e0a58ad913ba03bc56581cd01be032c06e805b137a35cc6c38cbf04d22b245608019005e08fc11e8ac50b22169c2d285a104f218245678adb158e116474e8c470cfa2b3469483ef15a63a4c1bf83c9070e341c24343b581be03742d085de8297052c4ee423b85320bca0a5c76304fa08cc560402184762b14041823315822aec3fa82d909562b5c0fa82250b2226f401083b515a2052c569810d1cdd0ed6067823d076a15fa010cac1157612ac56b8225004e008400c80e308c2119c5698ad10296346c4ee414b8742018401b8de50cea1bdc0a5866e8feb08ec5628233158200bc013802105862b6c6eb8e6915ae12ac56785ad0fe9375e1618adb056e2b1c7628dd69dcf119c56b4ee39b0e00ac0ab4edd9b622b0276cc4491dab0e7420a4ed38b220b4c56282cd158e0b6c56d805d056a3d842ecc7350bb13b4616682cf15863b361878aca9d8b168456c80cf019603340638ec513ba041c75e8e039c062b4a762c5a104fa2b625a4c1231691375e0868ad31d8a04144ee826f158603346eb8acf1d9a09926ebc109157e04144ee816303a2020c02d810d15a603941f78003095634a456b86790cfa1a3474e82c31bae2b2a766c02f019e0e52762c44908962b4465b8ace9d83058c72f4ebf8956397a75ec063020a038a753c29905e13a960e982bb0d193a7604182c10d2137e615c82bf158e37e45624e8b875e3432744c5ed15b11bbe74280f700c211240428e95158e3384377869103a607545658ad70bce375e32b8ada9b930d1c7644a239bae0822377c4490df2313c07b8061010a33845118ad703aa14f425580c515761bbc78c8abd09e61482511cdc919c20184042844901ee1a3c383868d1b522b045118acf1d1214dc400807b159a032c0678ea70659288e72c85a714453a26224870f10022b341f1847899c30ad415b82b9057a2b145618ce115b53a161f18801159939be13c8ac696af077c0ed8b569ccf0dd45644e5f82aa2aea72bcac104f62b1a723cd43019e346a720c26d158138ce1c28ac89c3f179c56d4e1b8bce2b4a705c55309cd380e2f68ac69bfb074c0ee81d9157e2aec75c8abc9bd7119c1da4dcd958a3c5c55e4dc983a2073c5abcb57157534562f28ad8988709b41398ac113ba301e2f38e2715a52ede27f8d5084bb0d1c12e4b8f84f22b025abcf1915792c760e681588b3b0a9458a45998b3a1662576c34d0132072a51cca39152e0fbc6764a3987c60fa4555471b95da1c6a44ecc331472059c5db489982ce05b40b78b1c905b20b45ab889d026622625abc12f0262237a416c831102e04d44164b418a1e2d5a59ec51508792bc60cf8dfc8eff11b43bf85ad005e0e52528c0e71b9125466c58c1d118f003c1e948ad904e231c09988ac8ee725443b94a47999209c2407cd15101e282c1398b6e948b049c0c8480f95e209d44fb427194a209c44078a4514a209c44078a4694ab041c6a7427194a209ec13e827114a9291613a8a4496670fbc1f18a9a84af0f2c0178256966301546e64509891a12e42504341811a022c044833d0682191c30385088e9b340c3a6832689df13bc59e4af98a26388a00ec5c70039))) (q (q (ReplayFast.packedGroup 6 0x2b0c1398d1913b908fe16d85a10d71087e1d38310831f118c4de810d05a206144e08ac8830b120c2888486825307547ab40c9821a36aa05dc9dd017604a45638069159e1144568806715862b240648447137a09bc560875916b6344c2158484817706140a380bb05a238220c2c01f004e0054014808d003a2b4456c8451159e167c3fd412980ce3b8a05dc9dd158e09cc56189dd017602f66b98b8e81770b6c771401f805a04a456780bd157a007c223845708a21a5c56b401f817a2af41748abb0176044400f8025028e061456b821f04b6127c56d818f08de038c11f8ad31e6e383c0838abf158e27740b1876a847f127c56d82631586061456b801f004a08fc55f820117c637e211fc25b030a2b5c18f821f02522b3c1748abb002e000c11f449f830a2b5c12d831f043e02f455e8129159e0ba455d8017003e127c5638e0f15a6165c55f80031a3a27722cbc25b093e2b1c1748abb04c6165c561449f84c6310c561425b84c62b0c1748abb04b62b6c1878acb059e307212dc263093d087e0c28ad7043e0ed43b1831f15a62b1c0708efa843f04a456782e91576129c56a82631586061456b80bd157a007c012825b03a2077455f8acb0402154c4ee821f04e62b1c7a483790fc1087e2a980cd01c234ac1ac8187043d096e1318ac30e922b2c12d82cf05ba2b1c6218ada84b716bc1748abb04c62b0c5648749159602f455e805d0176051c3478d9d04b6060456383751e2e0d84562832305090606136827303022b023a4c2e91576098c73745af830a2b5c05e8abd005a021456884670b5d1a5e56885af89fe109a131c2630b5e0b34563876305d22aec16c8acb03ba3b4a292c4671b490c7e00f8025028e03941da80e308c22b4a0c2c18515863bbc563876305d22aec0ef802b04ce3b4c6c3418585d22aec1878acb0a4a2b1c0c2851715920dd4385831e8b2f0c3c5658ac906ea370a0c2c525158e0ba455d80bd157a051c168818f0b2e0c3c55f8acb06f204241b081850431063e05e8abd005a00ac0418085158a063c56845978a4a2b1c168879905d22aec0ef8129159e12ac05d81111b16058c665830f13ba36d45654525802e09cc11fc07913b9063e2348297031e109a05ec0bd0a4906066d489dc817b060456d823f15860ba455d808102522b3c05d801f004a051c1688799017a038c75e8109021a277455f8ad302c6112c5af8ad7061e195c56540bd83022b6c1748abb03ae02040948acf00ba02ec223846908de118c34b8ad115ae2b4c37e80bc8a4b060456d82e91576075c0408129159e017405d8ac70ec6165c34b86fd0a4a11a4237846315a22b5c56980bd874212ac05e83d28a4b04a456782e91576060456d8ac7047e2b0c1878acb0cae2b5c255876303ae02ec040805d0b2e1a5c371802d0a4a13c42798ea08b2f0ba455d823f15860c3c565818115b604a456784570cae2b5a24fcac305d22aec16e8ecc830308fc56182e91576060424f8ac7180e27741878b891595127e0c082e91da22aea0c0c129159e08fc561859705d22aec088801f004a051c0c080e5076a1d8c0718ad3158e0c3c230845d15962b2456b8ad106ea38c43a44181847e2b0c60e82e9157608fc5618ac9061e2b2c0948acf08b2075c05d808100ba1a5c37e868f0d62165c088802d028e0dd41b08323030213c424f89dd05ee3a4c0678ad3084e17666f28ad0847f08fc2d7c02b04cd166e230854f0a6908fe2c8823f15b216840948acf15b611641748abb03ae020402e80bb1dde2b1c3b184958bb21a5211fc2e9025205e42dd823f05b6098a11fcbc314c616bc301812a82530ba455d823f15862b241878acb1c8e277477a802d002e007c0128147137a2e244098ac706ea0d8430e830104ee09bc56c8ac10b36182409482f1068a1252409ce4710252e261678b88847f3bd401585ad0b4e36dc11f4e47805a005c7234f01819e350a77dc2e91576007c01281471cd604345658df31cdd3bd601683dc9ddf0b341314ea1884e2b42603c26d180e2b0274bcea1159139e60a3827504ee2b1c75e89dc9bfb109c211850d0a0937e6563881384e627723ccc01f004a051c07283b501c6118c56942e9828e0562113c29710260a4a05dc2b50056361c05d40bd87de3a144ee40bb856a00b400b801f004a051c56182c505720afc5658ac7158a02ec75e89dd017a0c0419a832b092a09bc56040bd95860ae45638147004a0ad405d82c51596007c07182bf158a00ac17482ed06c102ee56182c715b611a4568846d159e0e842378ad7003e375c56982bf158a0ae456382c51596030c05f80bd01760ad4088802b05260a5c14c8323066a2b0455e822709e61e6435986b70ce21b8c01b852113ba14f47774dd7858e2b6c0a384631bf11d0e227845908aa2b4c5678ad1011a1d0a1d5c3b5137a1d0456683ab00e20fbc2038acf15b2169c1ee405f80be2b1404186790d1a373e6fe8aca9a8b16442c98d4515b136d616e81051b9d36ae1688daa9a3309b47138ac0983b310c563416f81de05bc03849538546159411045e58bca07840ea8acb157e399c73c45e588b20b0c0418c1d12a6165c2f2495381060b0c22c8061076a1a5c37e83ef028e254a60ec061076a1a5c37e83ef028e16444a9c38702b22aea143c2c3050d17963198ac286ff0b442ef423f958e2b642f28ada8297) (ReplayFast.packedGroup 6 0x116422b8ad315b602ec56b40218466007c066800b13ba09940108ac704fe2b643f985a10cde2b3a010c01f019a051c086874315a62b6c22585ad159d001605e80051586000e1748abb003e0394066800b13ba361c1348d75158209e413e8ac715b2043408485a715a62afc56780210005001605e82e91576007c07280cf0016277402d8273158e2b24086810906ea2b4c55f816303a2052c34686910cf21be43a080db159a001412f873f01a9052e04180811b99036e00f80e5019e002c4ee874100e22b341f780d59c7a2b3a05ec2e915762b2c73780bd158e2b2c01bc00b13ba36c45608037003e18cc1748abb02122afc0b1810d15a60774072805b04fa36dc65f8ad9047a2b142d28e9d0cfa0eaa05ec00b13ba09e413980bd158208cc56140bd803e033400589dd04e615fa034c5530a49017e22e84ac8093153c68f401f8092007c0c08ac2803f012402f82db15b6386c02f82db15b6012468a801f1bfe2b3a00fc00b13ba007c02485f5171d007e02f82db15b60b4c562808305b22b2c15a80e1009209840348ad1095a2b341cd801e80d32b6c56280830742007e2c884590ec6002c4ee805b003e051c13c8ac11e462b341f483d50df2055434881dd1575017e024800b017a2772024cac704c62b64024805f1586169c319405f80be2b4c563804900d2051c06d80d5089e112456d8ad105a2023407140d581b62b24563804900d2051c06a8adb05a2381c071817106ea2a1206acac70766035456282bf00be2b4c1da800b13ba016c0a580830929052e5648ac71cda373a06dc0d5158a08ac15f800b13ba017c56983b5158e012402d844708d611b456b8adb16ae020c34a86cb050d035600589dd04de0c7a02fcac7028e098c56c804908be0354561805f090e0614178800b13ba09bc56082a31592272c18c40d5859a169c35c405f8092117c06d404981aa012402f80db830a0ee2032c1850be2121a02fc59700920354567800b13ba017c56884ad159a0fa4567826301aa012402f8ad1095a2b341cd818f15b611641d9800b13ba016c1ea86f91d2e019417b8acb157e0b2c07781ba80cb012400589dd028e26f413782f112a62b0202fcacf04c601240c78adb08b203541d9800b13ba0e8402f80ef157e01941ea86f71b3a0bdc1658ac504560a1a032c00b13ba0fcc243856115a9017e04282630092063c56d82c7159e116400589dd00b63a5c17b82cb1b9e2b1434a822b1bc1012606a8acf0766051c569805f15a2036c562808b1bee37cc561849f00ca2aec00589dd009219d4162814a809307440ee804881b72b3c1d9800b13ba2b4c02f8ad10b2616bc56182bf01b619d458e8aba8b5f03540a38067059a1e2a2c9c05f15a22b3c56985930b2f36ec56145938766002c4ee8de50dee36741158e07050e2b6a02fcad301aa007c0a3808d1be62b0c02f82f7059e2b2c1878e5e893f051c7888df680bf03540a3808d1be62b0c567805f15b60b4407180651576036e56483751d99017e225800b13ba0fbc1da83b300b6007c0a382c704de2b04564838506ea2afc56581d304762b1402f8e9d0df20f540028ec100e1035656780e1093e0bdc6f684470766098c00589dd0b262b0c7198abf01de035456980db15b611bc234859715ae2b4437c80850f92052e7338aca81b7002c4ee82c704de2b04564829906ea2b146e785e50cea052a06ac00b13ba38cc55f80ef088e038406d80d500b6007c0a3818f1c1211746eb8adb15ae2b440ea80850d221be475f8f5a8b2f002c4ee818f08d2176456945939bda191c65f8db10561127e07082f7077326f45948ac88093012456543b39c86164431942638016277413b827d1dba2b0a031cd6b04c901261bc8abe801701242c885af0016127c563400b8b5e165c56d800b15b20074031814704c62b4c23183b284c7002c744404980162b641dc8049159e002c56c82631586164c24f8275158d127e0248acf0b2e2b6c0058ad9003a080455f8063028e0324168849f15a6038c56883b508960fb423783a115ae0f5429e8d168d2f1c4c23c45af80162b641dcc105020e380a1d9c0e305b63b1218fcac7158208ee165823a84c7002c56c86330bea395a12dc2bd0d21052e7738ad08093002c56c801d00c6007c74a8ac704ea09ec5618ac1009208cc01883a707660ee2005c59715b6002c5678311003601e2005c59715b63a545638ce119922b4c1da8201157e0ba455d81d100ba112c18f8ad50016332c4008da9159a2b040a586910df2096c1318d451585052e0418ac504da2b0c2d0826a8017165c56d8cc915a6080455f86ef15a211a41748abb003e051c00584ab15ae052c0408abd0f0e13fc29a8dc91ad9052e1008abf05d22aec6648ad3076a3a545638ce10896074402e86910df2096c6d48e411585002e1008abf05d22aec6648ad3076a3a545638ce1089607440058e8512a1002e74a8ac719c20ba455d8cc915a6112c1008abf03a20ed40058e8502950c7e22581d102ca0fac253831f001625422cbce95158e332470d431f82ca0fac18f449f88d20b4475e431f83a2129c0a5426388960f8c716425b889601ec4008079019a2b3400c83e3073609942c883d4847f18cc2358ac7072a00bc5938e1e83772b140e98e9c831f08fc08389dd031e2b1c56c8ee3019a06ea11fc18f158e2b642318147047e)) (q (ReplayFast.packedGroup 6 0x1a4237fc10d090d16c63328357017912de30086050b61102e25b8d590dfe102a3e9c5970b711f467ba848a8573191c15c47c983de06523dcc5730f711e2e076878a8f730eec2c6416582ca27ba3dac08705590b36132826b059a0ab23ccc0571bcd098e1318873026a20fa3c5c4490ebd1dd657e82190ad51d563aa883d026204bc48f475590fa20ac09a88468e572d4c6158bc485830b141608c688e4318042fd86070fe9054e09181528913073c244471d82161e2a337c1cf0cdd0e1e22b83868dcf0fb4599421186960842370c0831afd00f6074803c8dbb07a4747454180561502284c6030a111b6e1398f54846319ac11846c988963bc2349c10d1d05192e2858dae8c23039c668460f82c232322f5c4a3100917660ce8c4c899f144426745c58cc617620ccc1eb033116f60808c34853b08d414e455586ba192a2a3c1131851150600b897e8a13125c59a44f782c22902269c4b910c90636299818c899f19ac3da44c78eea2e2a25fcd3b07b61102258c0fd0aa908ce27f82328943014c6b2448981d2372a1bdc1d719f50dc61b8837b0c910dae16b8ee0831f063c51c83f307d60f9454a418f831e0dac1ff83f7153d0dae67384051521063e0c78ce885b33ee4661421d85b209a20bdc21d03ee05ea10ec489097d05ee48e88e3098e0874498817b12562474265836b0962189c3a987191216122425f81fd115e12840968f0f122912261b5821d126205ec495891d0996122225fc21d126205ec495891d099612fc2a3421d8cc2245410e860b1a16238a10ec4cf09a605ec258821d108a242c49588af03fa247409f813116a1134e0bd84e6896312c448a44cf924605ec49584c1108912fe23a8910896312fc498860b124605ec49584b10a2a14344578927123a14642578844897f248c0bd892b097e24442e28475122a24b42a0860d11c6249c2868d4a8963352c471448d8cca16f21e7c2351a6d060630d89b116361a4c7ee417b924605ec45781810a2e2114257891c86d7172448843278a26182c189c34b1c4505ee289817b1262199c3058649069a238a17fc5111c4505ee47181810a52249c49184910c22198c28b85c70c461d4c39584f7125a245430685111dd2342c482817b115d060633181808463144c6c241ff8c1a19220c0c4cf030212cc3e887d30faa134c49889d50fc62444422891d06a2248c246836b122a15f40e6835b06be242c482861702920bfc18986d90dba1b6c370874b0e421b9c1938231096207fc1b382b7079e1b221b5c4d3126227542b6836b0a1224521b5c56d06d6134c498891d108a1f8c4ea87d30faa2fc43ca87ad121622bc09f813105ce2dda1b5c4d31262247449189d506a221143f187d30faa11c42b6891503ee14245f887ad121622bc0988f7d0e3a1ba42f5836a8a13182c0678ae3125a079c61b844118960862269c923030221142598d030ea61c6448e892d0a12238c48a860d0262342c4574181899e0604485892d08ee238a0c0c4cf0ad607dc26989d50cba127c49885f70302388c471834510e20d4c48244d3899e159c2b58afd0fa61f543c584d30e1624c2269c7d50fa6133c57e856b0ace1e2c32c860f0f4e134c0c087548f17118c06d44d3899e28842b544cf8a222452263c48d1245130e2e1825f1925063e0c78cf6883b143420e83c3088512e625c84c3099d12e625c84c709a6252225cc85d0972217a208c4110f72252c43a84c512f11b2604186c88ef701541e54763821208823acc25f02920c520b9c14902e51d266108bd102c6295a3a1cc69064a31d22dec5bd0cb91d066b58b268e7f0d5c2de8aa88de700fc1de86f301251bbe09988f08d97074410246b982d6331234ac16b1c7119be0b48bba8be304bc09988b28bcb168465345d98c3a14b42ed86588b7b19941c8838f17c6196a151c4670545065e0c8819703de140a2d7c4551da916b602a89cd07951696076803318a637922cbcea31a85164e16c8e708aff033473f4525805600bc12189c7079512b602a8e5a818322b40608131026a210a060c879025e246a056c0fd015902e626e87230e0a1bd435f83d3018202e4102449f8c3a197224ace2f0cb910360b58cc51af238e21dcc1150d350ed62298f328767071c02681c48757046c0c94173825e05cc50b8728863f14ac5a042e9807e03a40cf8f2d02fd0b4e19a840c858f0d5c50742bf869a071215cc44508820a8e1d4842684c7098c460812f122d098e09881331151019e046806705b627f2130c45d085a109212dc08d08ce3d1a11fcbe71702057c540423d8c8e0e42119c1ef13b508ae5ee822b164a05b450d422b82ce05844fd41bb8cd60d2c77c418f94720fec550418586960d0c0c841818b7a24ba0b8ccff1139052e17d877a828f11340f0868c81b70b747a540d5827e2d1a061c0f504b502f61a58392817719045d4403783da2eaa010c0f71d21007e21f8d510a1a1112005c0511721001607f829b1e81000e002800b13ba000c56182b9058a0afc1378ac715962b145608ac906ea3a9a001c0050186000c56582bb006e2b1a001c0050186000a002c01f158e002c4ee82731586007c5638005001627740108b8e803f001405d8acf003e033c06680c7028e04343a18ad315b6112405e8ad115860ebc73c8e4515b102f605d8acf089a113c56b8adb0b5a08fa05dc00b0896) (ReplayFast.packedGroup 6 0x349c3bd475b805a06423a6c2db0cb51cde285892e8dd3022c04382b08aff35f452b436d8036109a1b3c66316910d4e3008d370dce196a183c0cd044d0a3e6be8eb705650a0e29489c2813f12e41b6883706da216404f88290b8e184c31087530da221ec506817a813f171c30986210eba1ba404f885306a61d341b3828305be1b14437409f82f621ec1a687930b8e184c310875b0e6e1d4c36883070e5215fc123812d0c1a2be4449809f111a123c14787b914650db62e386130c421d4c368836d02f62324394436d86da171c30986210ea61b4440e817a86db05ec49c85c70c2618843ae86e90ea61b441b689c512cd24e62e386130c421d4c368817b138a24e24e7c8e30ffe254240dc2b1139e0aca2f8c81b0be2215a582c267003201e2453c5ff0a95207641b89c511e515fe4c789c5112904c6098881d114d062e2bf8a16804b00940c5452b8a1614aa194c357065114960738f34804f009c29243b78c060eda563c0f7158d279e07b89e6938f15e44e347b18c021ec2493c1ed124d1b7608586dc8a8300b42a045798af22caa373c3310dcd2bee0dc813e95bf199c582433995be0ce22aac0dd0aa91cc60ed87308a8f00d42a341818b9606020a5c6130295149600c8524877305b41dc4aeb81ea3a92010c1d500410ede1db8dfc958f112c65949e783aa360a34dc16d0d3523367008ac689932b7c26444cb919a132c4f347d38bfe1f4a571c0d719a51ec630387b1195116ce69b85b28e8b057c602454386ae2b6a181c2150a262ee408d8cee813f143c7c0830303ee027c2a185170e8929061a381ca85f30a9417c45278c3a149a501cbff072512de230846310e90a2e30386010fae12da0c5c345005a005c2648a410516062c07145b595f62bac2da8c089313280c4c4452b841e14aa54fc05300612a4657182aa8f6314a4199854a8f231e443d88a9107f22a7a5a7c10113d12d2656581830a5212525a1cb1307912cd609f8002955b03745564b33869a07fa595c3c30b0d2c765c98d6f049e126c11c4b1b8aee2c6c1d38a7e8627144c1894b0190ca140a57fc0cd1ce92bf6178810e95d3142c295c52b0ad92b961fa83ed1409233646688c295c727a415748618c0a21842c440ab802e02aa1d9c3b3015633ba408c34b10212b861d38a78908f07d407145278a16211a20fc5270a06192c380841f13c529c615d814693830bec53844f9863a334a0aec515138104e60ae8138838f029428a81c6817b19ac10a80bc834b069427c417383f613040b94adb9a7a196a56cc61d0e7d0cbe30e832f0c112b5e0668eae95ab333c24a4ad38cbe079c1b04ad1819e037c10c4acf8e7a196a544c5e715112b36332837910090ca61948abc95972e5c6b6852f0a9524b649681c8956f197455b865a872f0c741cb49dd9ada33ba3d9c52d0a5e0d643d9436d860e1ca4123812d1e1e0db44714951869a254205dc0bb092a00dc32e498d9b82165a3e9c6030c0e1f4a3d6c7ad141e038c0808ec8903b04c440e483b86ae1994554898d0cb51fc611887f10a5e20ea2afc5290abd1fc628989dc8e7b1fc439e48078fe2201a40ac7f1102921c63f8887090cb1fc4432473f8fe21cfa250c7f1094120163f888048e3b1fc438e448d8fe2123212dc7f104b514963f885248f5b1fc43d6432f8fe20cba564c7f11b1d002e3f8800a81931fc406440db8fe2036a563c7f11b792b163f88eec95871fc45a14ac18fe235a2264c7f109910ce63f88338957f1fc460b4abd8fe22f8255dc7f117e129d63f88ca294c71fc45f14a458fe22e422bec7f10af91ece3f887b286031fc41804a418fe22b824e3c7f1138d1e763f8879c94731fc46fb4a218fe23d2250dc7f11e4d1e563f88794942f1fc476d4a0f8fe23b924fec7f11cd127e63f88e6a90771fc470440e38fe2038a018c7f1006104c609a8131107527be1a38b0c93bb1fc43318afe910f14a465488870a0d276e775893093a73ac428349c18fe2029478787831606328c0e449bd8cc625fe275856692f31fc430e85c51685254e14b8d3705aa196a4a8c0a50561252e2e78d5a86070d1c77f413b860604ea423c7f10a521b3c4238930929312ac57249318a523c7a2afcaa90bfe142c2af492f8a52198c2b547458fe21d1477b828d10c924b65d781ca9257173c3b34927866a06523ffc1090ffd248e5a48154923f19ac1a58d9a923b2d8459589f8923704c458f491794ea2de202cc059142924561378bce915f088445782189223112c1e9490b89e205fa482c2fb0c99238e1a680a5056522be1a68b0c816b02d403848ad8c120cdc675473f86860d5c56f873e902b2f8424644ed89da2abc6168cf88dcf0b5439044ed89da1b9c552432b977a369c4ea42a18fee0a8419582b28e3f205438f489d913a06840cf8b4e913b000c0ce8b00900f02244034815902a068c0ce8ae890fb142c24d440f881e274a43cc44f08b6115467e4011838200446b6487593760d82439c3a71e01217e22c83d68a6b217c29a48718c12219624c84970061217e331865a908f198c2a5856b0e3a159a422ce291bf61632421c43b1dad20fe23484228e7b022c39e483d8102365a415c4a506f50cce0f68333148901960868e8108c6019470348138196037c24348058cb62f8c32e47f38fe607023fdc1c10396143c5cb47f3902206623eac083056e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ff45fc83f917dd020e0418e76802b005401483c8936310141f98cdc91b327144e1466b8cd6191c1b9856c8e33187c46c830c8c730d2c30686651a1117ce30d863886ff15dc2e5861b14fe35cc07082db1a8626c216bc619058e2aa4330860b05ae1fac728818085af0d5c1a1865b15522b6c1bf80cd05ae0e4c15782a70a990c263688719061217cc53249198b8e359a473c2e711cd21665a98a4d080a0fac52544cb849a092c01844b590b201c213bc4cb096909d613b8919154a09d452d491984fe246213bccaf14de09dc6364b5981fa27a251ec061010a114434845938bca164a40dc05700a2206a3c9c4031d361e4a51dca3b07ce100451e4a7d84de09b453e8eb719352c7e69d8c0d1ae210f2577c66b143126364c68d42943318346824779809e1de46894a138b3e3d0a508c4490ead27ce375832c918f1a8437a84ab08ae231c1174941807201c445880ef184d08e63be8238885710ac3244915922a25044f9826d15de129c50a49f39496129c5094941845a09e41398bc69133079c0f489d482cf05b460d8167163d05965bd889902ca13dc0b58a1082cb22640b289f2922b25042538bc9122a2862591cf29059e3712546c553193e2c8a545ca8b07d62a3243bc07b00f2033443b45938d5a164c3854a3b98720fd451d4b4d81c237a25a5c07b1992040c6634a738ec603746e14a29901e1d14514816102da286413a8a149453245c52f827514e51d163a2816102da28a25a2ccbf0c660ab25a0c017171d2ce66be8b3900f52cee03d810718bd250e16786ac92832bbc628491b843a329c35648b5916a25044a2891b12852c0612f8149163d2bce1ef83dd019e28aa54dcb7f13f60fa45be46599cb23d0c32c4a4588c61c2a320c6411ecd27c663c84571901278e5c08b7d07c62dfa31cc5cb0c71258e3f8881a913b2a6c38547bd80061ef41f1889d182222745798b3a91472db459386ac90f72ec4018824d138d1fc62bd824b0b19099628689d680c709943be80628883291422047b587662a5211ec641047911160838444803f21ec00f464b8a222f2c32580e28f67022c3da441f8bfe107a3d3c53117c91c9e12d872685d714c42ed87a6846308c417587f08b6300bc4b14231842a1b7c11880bd0e6e16c43d943b39c7e2eb2055c3b3015635b22f7c8a30bde23ca4e0c02d0325184e30989c112cd27763318bf486a709041a9415d869a0572295c66b0a550ede23483b68fe31b7c3f842638336098a174c1cf05d11d6e3ad89e292eb072c08d8b9692df27c44dd4969957e0aaa4b3c30d12e90c7e36f8513083e0c7a1b7c36f131d22f66e087c2908b022404685068fb70d2c6a4474b948a2c02310c6630cb23aec3cf4303845a2bbc52540ab81560c0a1d9c2150a260d2c1d9457396162112247c5d10b110c0e10a851306062772186c8bd013e183418984d912ce171c30986210ea605ec17d830d0b1a15cc3a587db091e25ba186c96707761f6c2e386130c421d4c38c8d57061a25a23edc8ef117a18342878d4b013d17be09a85ef0fb6188245ec9670b8e184c31187530da205ec50688bc967304141594b2f8c8e0aca591c50b0a09131e0ef84c68a033a4c28084bc96331df46b5422796ea0b2c1134b1788c6118432f4aef845a2e7452d48d98786274217cc04f05f1234e7b18952919719941ac8c0e896b236446584b511a52b8e1ad81909237097c0a4891a956700640534a9b8fc6177a001caef1672000a3a6c26516da1d3254bc553092a079c32e4a8f9b4e2ef432e4a37832a07b40f7865c940714cc5a0485b96462d1451b815f176920ce434885a906313a4571448b9066122c41847f799ca282a2d9c7f70b650c7e18f80e293d70384132416382c6280c50549e193c227aa438c01b005e0234438842482eb1aac0ba43ef99c62a3c1f78cde8e571cac5474a958fea0ab252ecbf707c62ff237fcdef0dfd28ce52e8a3293c32c5c58c49b78ae215ac086846109051d165d28745156516d62da89e08f532f341378fa08e57338c1fd8cd882c71cac0b48163165d100e54d8a9708120ff42018a948f272d643d489b70f252cde1ff89e0904f097c4134aaf8f7a27841f48aef00062abc0cf8b36955f2d2c1f48b4c93eb27d413689f695372a5c54d83ff07ee2aba54dca9b080a33c25c7c02d07952e266008f3114492a5e54b8b8907f20fec5594b89955610046804b7788da26ea501cc2b14511c7e55e8a028b6b1c7c13785b4962f10141f78b1690d311d44344b5b96b6295a5b0cc7f02ce2f4252cca5b07ca296252ecb6114ba0ffc6444b61880a0fdc52c4b5f9922322c1f18c9496b731e41f78c7c952f33d46768407152d2d5e6db8d890725293e6388fad149e09cc62a4b53949e31941f78c62922f2d4c139891696a72dac0af8bd896a30f1c0c74b498b0a063a595c5651b312a061e382d8946728cc52f4a7b98b60fbc62e4a3399160fec64a42578b0a095a4e2c9c514ba0fac52d49c587e61014647488d911a297a4e1ca5f19220fbc64a4939993632641f48a6a925f168c2cb48939d8609cc446cc8b07d23242443c0cd01ba086a43dc45f0dfd21be6ee821a90b300d401980028f2303bc10444ed8f2213b23c9c7a9174d0b6616c8793197a2a02429c47f031d20de72c8f430e15207603781748f73142c44347939d8e0f8c53d475d80aa) (q (ReplayFast.packedGroup 6 0x320406580cd019e0a7463e853d1842285c583810314ae00cc02d810918d6113429a80e50eda1a1c37c86db150e0b8c3af851b0d920f5c63b85910b0a173a000cc81017e31e40008b07046a30840818a57053a31f4226853501ca11e438886850ed90b7e6e98bd0846b01fc030829d18fa113429a80e5046a0084715423585be0a7463e844d0c9e295c0828c6b05760adc63a8c6912a21c4434280e50f6e311411a8d37066a21cc04b464f853a31f4226853501ca1a5c1c3c06b03ee14d40658386860f1c1c20a42df990a0b7c6358105021201841838652870f19f4327430785be31ac0848c21020a295c14e8c7d089a14d407285d70d2e14d406586f90cfa0e1c308830717a1194e610807f053a31f429a80cb004219e436e42df853a179c63e4001817e31e4640829d18fa03fc635800105be0dae2f38c8485bf320463d80fd1842075407f8c6b01f6295c14e8c7d019e033416f8c69056e19d42c885de85bf03fc07d80cd150e0a7c7704001853a31f4226853501ca11e407e8c2101f6295c030829d18fa113429a80e50e1e000407f8c6b019e272415d82bd18ea321416f84230f5e194c43842df81fe31ac15b8c69057a321407d836a817f32043f082df18f602fc58380ff10ca31aa1b5c09d06d62a1a05fcc810fc20b7c63d8535017e1a1c33e886518d604240828c2114ae1844180816916c502fe64087e105be31ec1d780c7017e295c082810318d6308415e82b7190a31a441f8d510f6e12a42868c4516c6358411a8a9e817f0b7c63d80bf0a6a03944328c6b021230844938b6302d2068c7298610924f0a7463e844d0a6a039472a830090e7067c60a430180d614d406588730c210b7e14e8c7d089a14d406589510e261c4433e87070d0a0b7c63580ff021204145838c2114ae12a4180861090e735ec3a442df853a31f415d82bd056e31d463482df160e249c4398c76924f0cb43cb84f109e6066c4938c1485bf0b7c07d8773190a0a7463e821f1db231da4a8c535053a31f407284788fc30a7463e8c810fc22c1c07d80ff01fa295c63589510bce17b44328c85190631ec10f8a1118ed254652b805b18420a7463e844d0a6a03943878001800220f443d87488003016c389870f0cfa0084000807090cb0a7463e85e70bda32147798c828fc30a7463e8c81089a14d4072807f0fc22f4402e81df0d1a38aa3f0c29d18fa320422680e510ca30840818a5700b61f84486c83d10f73c6460a486580fe0a7463e8c81089a1f84010805b1976295a3f0c535053a31f40728e2a8f8734ec63d47a19c7a31e23c4c05d17a11ce65b1872118f514d614e8c7d019e14d439c8c8307f21e2239cc535142614d40678c850e721e2671e8c768e730a7463e83fb14ae04142cdc5e718d514d614e8c7d16b631e41f184bd900231da22dc4bd0d1d0cbe3db8da918890a7607289c9021a0404085810718d62c1c6108a5700fe00cc02d845b190a0cbc29a827900e231142cd84090db615743c48c790f461ce42c2829d0d0a31a44e282b718f61144347478988b632140868c6b020e295c50986da88130ffc20483f318ee320c10f8c788e43066c0cf8c1502361e822cdc1d503a63204265c65718e90cbe0838a5702163084065832e88b7041c52b8101160e00cc0858c2101ca132c22d8c810b361e8c29a80710c531d240b48dd516c5166e3148c7f08b632042658c77021a31ac0808b07019e032c6a1859b1a760e642788c7b08aa105c386868b1d65116e0858c2103aa0404583810714ae116c0868c6b057a132c63b805b1d951b7652b8c210c9f0cbc3084629820e0404583810b1842132c63b8a5700660ffc0b785358cf61a140838a5702022c1c04ac03301ca0252280c33518d1132e1ed8c7908b2043463582bd020e295c02d8101160e01fc07284cb0d1e1a1439c430186021d22265c10b184212f60e781d10937305420ecf1917a10f3e2548b628787308452b832f8e920c1e0b483019af62d8a165cd6f1726126a146c60d1a11088631a8411149d072612187f0830f238c1e786c482bb186c31b41318262217445b812f1219036650d873d0a69028618087208047183468580a11e1e0d340e3811b004636fc4a8402381b20284787834d038e046c04480a50c1a008c26583c3083a2c0c3e18337136a3c92011c0a11e1e0d340e3811b01122974471815d00462b142c683c300620a340c3415d91c60b2c1a680a1038e036452e860d031214043fa40d981423c3c1a681c70236022430685ff0c0217f4404815d138e18a406c41879b8e35b20aec0a11e1e0d340e3811b0112132c2bc86290bfa202430085ff0c1a036619785d081430284306834d15f1028652e80a50a2a0d3430687890fc212f468480d9084e057405086dd176221ec432818712ae280c0e4864f0ec6088408e83070d891b763c18a5d0b0a273a0aeca5d0a2a1e2436e895714c9036652e802d00360f0c06c822101ba05040ae44bd897a042c5254a658996273a52ec515149b18346a54a4b890e12f24e2c429078d270e0778d80936316141e3491596a225821f7c3ef13622a2a325c915149d191629485110cc617e432285f70a0a24c432e81ed05ba192c2be809d0fda2f7c08482ae881f174c2074847873a0ed457380928c071184423412b8c06181409543ed93860fb452e8c0287db0f9c1f68bf29387) (ReplayFast.packedGroup 6 0x68c57a809280a7014c34380cb019a033c50b8b070206025452b405380a62d8c06580cd019e285c583810314ae000429a867d0c22057c1038bd080a7032c06680cf142e2c1c0818a570066042400086010c0e14d414e8c7d018e272408e8053013208dc25083990ee609542c28c7709fa3ad204cc10302122a1a029c1090206014a023c4f10132011c60a8127160e067c0d08c2116c6040c084813b00a7014c543413b800213c404c8047182a049c58381a116c6047471b4127800213c40238c150132066c07e8c21033a2d8c08e8e16808f02640cd829d18fa002c640844d0002032c0938333032231d419b81e118d2011c58380fb01fe03f452b8c6b18421b8429e83650d820f0c3c84047800202640cd81270196064419b833318ea0b040058c8103c2053452b81031842068c5b180470275053614e8c7d0016320422680e500b600cc3af4099853a31f40058c810002039404c8b0700fe053461081030212295c635805b0066054c1038bd104ae33cc60a8235012631d4538868284af00cc79642358206295c00085350666069c3c6815f16c5081e09181c282a7002c64081db03be126a0a6c099160e0a7463e800b19021134000853501ca07dc29e81d5029a31d40a98bd1040e31dc11a851f0e661b8c35286c30f9a08145b18e4b0e9108d60058c81019e12ac3d0420795ea1e5a0a6c00b1902075414e8c7d0a7a07dc00080e50196053410289e706ca31ac08286290e9105360058c8103aa0a7463e853d089a1aec0a1c72f0a4104f60308c7881330a7463e800b1902113400080e501f603fc07e8a5718d6308402d809902a631d41b282bb13ce243435d4099853a31f40058c8101fa308429e80ff18d603ec52b853501ca033c5e887490d961afc35d867d118e25042658c790bce31dc71a859f1909002e0008535053a31f407283ab18420c040058c77027a295c2d58941007219e433d867f0d5e1a14360814d182a02643cb8c2f040a2c1c29b80ff1a9a31ac278836502fe31d408b82568133050c58383ab1842053460a819d16c6000408e80991c2d05360058c770a6a0a741d5813d0b56295c4a086790dd602640008c7d0196049c0c987870a35050e0058c770a6a0a741d5813d0b56295c4a086790dd60264610800118fa032c0cf814d182a31ec093819309e20cb209ec0990756308400080fb160e050c0cf81a3182a2d8c093813c8133002c1d58c210a6a0a7463e8099020a31ac53385e7190a195c63a838d06ca24d204cc099182a066c0058c7700020eac61083010a6a0a7463e80e514ae16ac4a080390f1e19e433f8c2f160e1abc36080ff040a31ac29b83651a9a31d4278815302fe045c5e840998336002c63b80010756308418086050c02181c29a829d18fa039406689c9040e295c2d5805b12821e3c33e8b0701fe08d404c809b18d622b43e08c6918f611243ea42078336050e0058c7700020eac61083010c0a180414e8c7d01ca032c4e4810501f631ac583803f0f2e1a2436085e7190a195c63a83650576081c23989230f121d7a005c001075630841808535053a31f4072800b14ae041407d804b18d62c1c03f8e5118f2018422581431c962d8c01d80930d060ba43468c75057a195c64241438336067c0d18c1502862d8a180c1d303a231d412bc15317a105360d1814c80170eac610864f17a2074403585ab00b6000414e8c7d01ca394463c844b04ae03fc0288c6b0ca219f43ea8c6904820c04042808118f63054093800a8603000403583ab1842394463c825701fe31ac02d864f17a2074414e8c7d089603942d580510ca219f43ea8c6906021b9c63a465180d6000454384cb046e3c82180c06b075630847288c7904ae03fc635829d18fa112c2d5805b0a6a2bac33c8a870602132a327c001019618a609181548b570eac00086050c02032c4e489230e910eae00086050c02032c4e4810314ae0eac4918e0b16c10eae06780cd0196285c58381030755146e278832d18f5132e52b85350c222c1c07f877287af1a0438a8a110f850eae52b853514a10cbe2248c7a829b1c845b140bf87563052000c001017e31e40a68b0707ae0a7463e810518d60dac030829d18fa112c265810318420414635807f15d61a0c197413d808e04f21ebc14d160e02fc63c80010a6a033c06680c714ae095c6108a2118d60f5c543851b060231da28dc0330a6a0e6c3b684fd8d0e0e1e37883be860316144b04257960e295c019829d18fa112c29a80e5070e1a1c384871308f214dc6a684f101ca032c25480930e9e1ce20a6c0bf000203ec07f80fd14ae31ac0a6823518ee0144543827f190626c404e825685d30d441b28aeb071a1f9211ac0ff18d603ec52b829d18fa31e422580e5019e033462385910bce177c642414d984218a452b40bf80020a7463e80cf139202fc641814d160e03fc2f68c6a829b27240678001017e320c728829d18fa08d46358109020a308452b83010bc632140a68651133d053663b829d18fa023c64180010a6a039406589c90b5637ac63d843f089211e429b8d4d1ab613c427e85c7182a25b43df82e9029a2f42180cc210e261c4433e868506020f3a11ac001053a31f44e480cf046a02fe4978e5880030a7463e80cf13923204000853d1842042463580bf18f20f5c50983df0fa634fa1ebc29d18fa08d62f68c82817f))) (q (q (ReplayFast.packedGroup 6 0xf64588ddb142100e601c816e806704fc08f85370016066c0198b07009a06d40d78c21182a073c01e8c77012631f407b82050d7e19f4458809914ad024e01e8c7700662c1c0da8c21035e30540e781bf023e066c29b800b1392295452b803901de081435f867d00e20ffc09d403d80662c1c0da8c21035e30540e781bf0336047c01e83db012603466888a56812731e429b800b139203bc10286bf0d8219f40498c451a520fcc09d4093962a10dc4e4859d053e1de46358c6913e21b8201ec033160e06d461081af182a073c040819b023e14dc0058c7d01ee081435f86c30cfa1c5401e8c7900c2112c6c08e4b14ae2d6c694803f05c6311417c8c6a807b000401e807d14ad00f60198b07036a30840d78c15039e047c29b800b033631f407b82050d861c5435f867d037e144c035803d1a5231144e5803f05f23a343b9403f88620cbc23c403d80d60e9c0198b07036a30840d78c15039e047c29b800b033631f407b82050d8206fc026808701a2101c2028c8318fe15445fd8799023a071c01e80308067047c289819b011e00fc63b8e4b14ae024c610803318fa049c5ad83a7097e2fea019c033182a06c47258a57007e31dc08f89c9023204ee3dd8c7e8233066c00583db18f20fcc3c64033812630847258a570066039c08f819b0a6e002c72e848881a31e7c7288b5a8127392c01f8c770336047c0d3820d042a305416f800b03ae024c2ab8561190231fc41586a30d6233cc27884f31a1e31ea049ca5701ce016c03f8c7d01a2024c22584490f8631e2068ca5701ce1a0c79a409383ae1abc3468f2b056a0d54191836118e901ce0e886cb094e04ec35d40479a2231da01fc03f01ce03a40688a56807f047c000809318fe011c5e88d4f007e066c29b800b14ae1e3c63e856102d9011e0498c7f023e066c29b800b000204640ad8c8100e6295c3c78c7d0ac230840ea82050d7e19f40238610812700040498bd1033e06b460a811f0a6e002c1ff86110cfe1b042448dd3184106b60398a56833f024c20e416d984239743654093823e00fc289819b0a6e002c4e480930d121b043658c21036e388a0a8c0010905051e15a80e282771bd435083d3001e0542093c0f7001600cc743411f89ce104463f411d823e04741d389c9024d00f634480ef00b602040008c45004e00f413c821f160e31ac64284371e0e0bcc43c82b5018902fe1eb88b080ab368c26f400b801630840298a570276002c610800100aa31f42b080bf1026086a05fc00b1842015463e8561017e2c1c0298a570066039c000819b090e111c22f845d18f231ec04983a10d06045e375841481a70f6c63c40d19b42308205fc0bf0afd01762eb8c8480ab01546be80550016308402e8e1516c501760058c2100ba295a05fc00b184238545b1805d82be054a02acb070016308402a81e3182a034c0b68bd114ae057c5b1811703ce31d40a380d1017e0174076813f0336082c3e787ff18d1034e06984bc828b000403e405582da2f440058c2100aa31fc5b0816114ae36845b1405581a631dc0a3816d17a2002c61080011392200452b815f16c6015410c8763036e06e47554055801630840698c77028e05b45e8880114ae057c5b18e7b00aa067c0dd8144833f051c0058c21071605b45e889c90002034c63b880114ae057c5b18e7b1846086a0b6c00b1ba230820a3c00b1842051c0a9cdd117a1051e0a3819b0002034c63b807d14ae057c5b1877302a631ac10f836a82a7295c5838c79029a1dec2e783a90b22169463d41478002034c63b807d14ae31ac23885e70bda3214641821f16b6051c5e8815f16c61d740a6c585150d051e598813116c504ee63f8b6102da374c5b140d38002034c1fd807b14ad034e58383bb08e2002c61080530276051c0698e7b029a370a0a3c00b184202fc52b805b139239ec0a38eb50d161c543ab853714e60e2c1c181531bea07945e8815f16c62bec3244153801630841c1838b1d6a1a0c63a80bf1392082c55f8153059232143248c2314c611a40d68b63190231ec3818c1482a731d4076807f02a5051e0058c211cf631d405f8a5700b603b403f8001028e066c3cb868305e60ad40a9c68d03ba076424d41478016308473d8c75017e295c02d80ed00fe00040a987110e1e1c1c17982b50d1a051c0ee81d919023b645e88c15188231ea0a9c7570a6e21ba0a6cc750112022c0468a85182a31a421f83250fb104ee0298a57160e0534378805302762c1a0a6c6870ed904ee6358a57007e1b6c07d8c790bce284c64241279a7e0f7207dc39b077d031e0e18bd0817f113c2268c8514c6320204cc0011a35002e005809780a6295a04acd7d160d014e000807a808f04645878c77006601ac3d183fb1a7631f46868f1918f61d8460a819b108d002e03581f702d22d8c6d987488003032c0298047160e03ec1e18047160e03ec52b80ff18d6002c640805318420a7463e80e5012a31a4000829f150d02560ea853d089a1b8436087a48003011c58380fb14ae016c07f8c6b001632040298c2103aa0a7463e853d089a000430286010c0e039406689c904820a444568331182a31d4040836519a9011e0058c8100a6308414e8c7d0a7a113429a80e508f21c443428097012a2d8c0298c21008e032c0cd819f017d025614e8c7d001632040298c210a7a113429a80e50076) (ReplayFast.packedGroup 6 0x4054842d086231f463b83f70a72127403b84dd09c6129430f804d17a209dc692819d184101de0198b63022a002c39287231a721a8471c860f033a028a036c03b160e01540228021190231fc0198b63000231e4251806d015210b42188c7d18ee1b246308bea80db00846408c7f18f2128c02a803316c6002460a81150016066c08c8c77033e31f40dd895480ab00846408009182a00ec5838c7f0826000452b81c7023e03c463e8c6b08ba10b469d82f918f20fcc02a819b18e6047202ac4a300662d8c00585bd12ce31dc24e80550bd500860198b630012305408a803b160e31fc00089c9004210b4218843318fa31dc04780a500ee295c079869b033a30840f4806c80ef008401d8b07086231dc2168c7d18fe00cc5b1807718f22fac37686f10dea1c4c6378ac701472f4403ac075184101de010803b160e023c05180a500662d8c63f843118ee12742168c7d07ee002460a83af016622dc63e803316c6067461081e9017201dc188836b18d502e60198b63033a308463f8c77093a0004641858f0c7a171c4c840b380023642047c03300762c1c010843118ee00045b18009182a04542168c7d011e029c0cd800b18fe38e434f867f016322c404b408f80662d8c63f849d00860fdc005804514ae22c433d867307810086010801b0c7d00866568c7708ce00cc5b18009182a045401d8b0718fe002c00080a9033638e434c86af00423084212854109e205fc0eb80c6804300cc5b18c7f0012305408a800b1c721a740e7840d18fa030c0f9813a8013002464080210336081a010c08f18fa31fc01d8b070012320423384ff0fbe31dc0198b63001600845e881131c721a6437a8c6f176e31e2010c009190204840ad4009811e31f401d8b0718fe104c0198b63001614e405880b3035230840ea80b901ee081435f86bb0d4a1c143078bd103d6002463b84310376108c232813d03b9002607b85390016075410286bf0e0a1a7435d808d082600cc5b1800107ee1a54003800903ba051c01040b3816200ec5838413011e31f408f804518fe14e428b803316c60eb4218843318ee127446185691dfa07944598bd105ce082c635807718f102c601d8b070826023c63e811f18fe14e4226803316c6066c1d6843118ee010c24e83f7016211e438986f1078102c60478c7d18fe00ec583819b0826047c1d6843118ee0fdc0198b630086365429c844d02f2002c05980b101ee03e46108c6b03ca0a6c6cf8bd118d231142528229098e124c0d2411f94ae03cc0e3408f80762c1c000845d085a023c0cd8c3c811f000401d8b07085a117461e803b160e023c640842d08ba31fc0d48c21084602e629d803316c6002c1cc83a9075e31dc63c849d07ca128c05c408f89fe098201dcc7f00662d8c000808f0076047c61080e90346049c0078c8102da305427f81ef1a1e2b2463b849d035e2f4409c8537046506be27f8c41035e06641a38ec915fd05b608f8c21024e32040198b630346003c63f8115039e04ec0f980c30d3a1a540b68c770d7a343c358890a81871afc061411f98fe002c0298a571a7631e41f98611023e06c460a411f80a6104c0f08c8109fe34b4209805303c2320427f8d3b18f2119c63e800f03363104695811f17a1082e3078d410bd5047e0198b63001614dc08f8c81040f13fc3c3802d04b1047e22581df023d07960f18c411a6a34940908d5f1df9049e20981e100662d8c63f800b01d207540d1853b001e08140cf86bf18ee1be409341e194ae039c0e3cc7f18f600cc5b18a57006a002c0e38c7d080a14e42268e5500e1077639786f5089a14e463d800b08ca11a463c8c850946178c42f8595122213842eb86230a3a0e8c41e89d883b30ffc24e885c838f295c000805f18fe00cc5b18035001631dc1ff80710cf21bd4093c5eb024d070e0198b63006a002c22e845f18f631e41f984a31b1a01c20ddc3eb01f734ec63c400f81f6003c005803316c600ec63e8c7f0376051452b41bb880a024207dc00f18fa00cc5b1803b001603ec52b809116b6101c7288c83043e013438584e481f72004007cc7d011e002c63b800f07c631e469d843f009a21a2007cc7d18ee002c0198b630076003c63f80fb18f206e602684e681f71e5c34386f101f5003e3cb86870d3a03b424e8e39001e1bca0d6c561035a30820dbc42902a106c633d8685036106d62b08484836300cc5b181a10a4906be4d9825d033106b600585370a9e08140ea8c8082a311740a8416d80662d8c0ce8115001631fc0b68e3914ae067c63b40f589522c1a061c001159211740198b630d6638740618c6b14720b3c3a140c380662d8c08a81cf0d6605fc2788001159203d464280c31aa231e2061c1cf0102018422c80c281eb002c16882dd18d603d463a419f8752012c3f3416d80662d8c0e786b918fa03bc3e283b9190231dc7288d0f18f213c41f9866e8277073c0198b63022a2f4409d8a5701de151c1dc86b318ee05fc2788d0e827700cc5e88b63022a002c6888c771c721a643508d5d024f3a2c63c40f581ea381208fc11309561fe4117411d80662d8c08a84570016128c39884f11a1e31dc08cc5eb100638e205fc4ab0839013602683a71ae217146a1409980662d8c00581f303d207bc5e88c21182a06743654093801622c434087150ead013663b853718fa002c02980bf14ad)) (q (ReplayFast.packedGroup 6 0xf3a01fc05b00e9001e01f8b0700662d8c074800718ee003463a82c903a632040048c7b010a394463c806100b900fe0038c770042320400089c9007e012403440759aee05ba01fc00718ee003463a82c9004231fc64080011392394463c8061007e01a663e8461162a16f421b834d1a26120201fc1d3001231ec042800b000203dc29f8d531b021c540cd803f1dad001e0068c750592074c0108c7f001231ec042803316c6002c24e803914ae01a4003806d8a460252034c00918f602140108c7f001a31d40e982c90072295c0198b631afa2c1c074805d99721a3a02ac0e9012900e602d83ff01de35dc01c400d804231fc0048c7b00662d8c0068c77008612741ce805514ae0ffc01c867b0ce60ef202ac03316c6008463f800d18ee1274640800b0002015464283f113fa2c1c0448523022a305202ac03316c6003463b8043190207d4000805508c2286c63481f7058601744fc8089010e30540e0871b160e1da47e9405d801231ec6348c7718d6389c6228f1b0d9a1c342d7400d80aa034402a802118fe00341f980d2801b03bc0198b63006a320402a802118fe05bc33d8685001a3b3c583400d8cf634e433c86c70cfa03bc0198b63006a016c0fa800108c2286c63483510016021c2de89fd0c0627e40cd8c85056a31ac143808305123c6c00681cf026d01560108c7f1902002463d803316c6002c0008c7d009a03dc29f8b07010e27f4642805514ae00d401e840502de31dc33c86810bce0144363871518d600fc7a882f918d23114114828680ab013404a404998fe0fdc1f5802598ee394463c4021990200840128049009a02545ad4049990200040244025990200cc5b1800b0002009402a8a57006a03bc038867b0d0a0174230854f090210dc07a405d801600cc5b18c8100aa295c01a80ef00e219e4357800918f6008463c845100c202140268b0700d22f440e8868d00ba07bc0fa8c1518ea0d5470e406999020134583802118f2002c0198b6300aa295c01a80ef00e219e40f9805d039e21ea02ec087001231ec22883a10dea0f54030808500021a3415a80e308de017202ac145004901360198b630346003a022c0e901de15fc583402580020094230804d090d00960048c7b004231e422883a118ee009402283d500c2021463e80f708b6164415a85d71dbe3212026cc77001231ec0108c7908a200cc5b1800b0a6e153c63e80f7007a11e452b87110d0a12a404a4045801231ec0108c7907421bdc012c67300662d8c02183be804300040dc846b1c75002669d8009160e0114610803316c6068c007802118ee010c0058cc914ae1e8c048400981f60114610804d085a31f40198b63004231dc0048c150102073c012806d00aa01a40468001056a038c0fa8c7505820aec635829b15660a4a036c03316c601146108009182a073c040805500d201342168c7d0866008463b808d00021e0c0e28347004a0ad407181f518ea0b241608295190900961f1844b0736018407b80430d1a1bb41df400980aa01342198009139200940d986490aa208ca012c0690002023402a81ef01c613fc3c387c9002e029c1ae802480ab01342168c7d004231dc1f1844b008a308407b803316c6002c640805503aa14f41028479033a1c4c60a86f9017e1b22034c04d085a31f40108c7707c6112c0228c2101ee00cc5b1800b08ce106c640805503aa14f41028479033606743878c15118e26cc5e8404d808a30840108c7700662d8c005800102a231f407b804d01be111c2338c8100aa075429e8205033606741d680a9182a295c00b88b1032619e42788142809b03ec0348045001200cc0268a57075a2f040368549057e13fc406406d809a295c5e083ad00d201140198233057e143c212404d82a231f4225802118ee0e6c030804d00d2145c0228c2101ee00cc5b180430826002c4588c470cf21bd435786c90c2a01b429b8233182a020408a81cf033a1d1c0bf8e1d0cda13d424882fd0aea1cb2036c00b02a231f40108c77116219fc360844b00c201a40228c2101ee02340198b630002026407182b500da305427f842480db02040e7819d138501a60228c2102a231f407b800b190211340ea853d00aa08140cd83ad14ae31f4010809318ed0156005802118ee1afc33e80b0809b008463b83e301f501160048001008a2c1c026845d085a06d2026cc7d01f6054c225800900aa002c0108c77009a295c45886790d4219f4079805b000208bc64085530466096c60a82b50102075c348405580662d8c0888113018d013604a8045804200cc5b18045182a06840078cc9009a34ec3d1404d806600845b18045182a06840078cc914ae31dc021800b0121011603f800900662d8c0058eb917a2044c0348c8103be011453a82b51a7631e44f884ab1b16039c0758a571d2a31aa022c0091d722f440348c8100662d8c089802118ee002c63e80fb07c6112c01dc22f09561aa437e8e64804300240198b6300163c1c5838d3b18f206dc63e800f01da068c0d08c21182a389452b8b5b096a19e475c8bd1118e01a4640400980762c1c02a804500123c1463b4009809a066c03683af08ca01540048c15004232040ed803316c6045401d8b0718fe002c71c86990d421abc307817f17a213c4210842d18fa103403a404d80da00ec5838055008a00846408009182a31fc0198b630016) (ReplayFast.packedGroup 6 0x8bc1bd8bed039a320460a8c751b22311402084150e1219c4112822918d20b4c78b879d05aa0cd478a837906fa14c432a8195054e2a52010cbd118f2002463d803316c6002c52b8035004a00c40108c4e806300cc5b18bd10226002463d8c79074211440058b5b006232041178039860e1a8a018c0071a423082012c03114ae2f4463c8007184212ac2538c8118fe00946908b5a804b00cc5b18035001231ec63c83a108a2002c0128c7d01e601c408b8678804b31e40038c21001231ec0058d2d004a13c421b874f160e1c2433e8610806300cc5b18a57006a2f44089800918f631e41d08451000e30840058c770f4600ec640803118fa34b4278874f070e1c22018c00918f6002c45886790dd63b62012c0071842154c0008b3e80431bec37e86a70d0202d45c5400d8aae2cfa003c00d009a2c1c003805b0afd001e003800d18fa14f407b800918f6114c0ea808500662d8c00580250d221a3c6c086a51b3a066c0ce8c15008a00340108c7718fa0e9c0188bd1007217846424031800200340268b07004231dc02880a7010e04844d9856f006223341918335044a0a146344025804231dc0128bd1008601145708c85057a00fc6354045801a013458380451afa2d6a022c67d001a31f407b803316c6002c0298ab114ad010e006804d160e008463b8051010e001c63e853d01ee075428b800900662d8c00580010d7e0814104819b033a0b940538843182a31ac14d82a5024226cc3a582450a05009615a800d000e31f429e80f703aa002c000802518d600fc64280390d4a1afc511403980662d8c089802118ee001c0058038807f0ad4006804d160e008463b80510002272416482c318ea31a47a8829b08760dc417a4025801a31f42f38025190900e61178ae118f100960198b630226008463b8007001a31f429e80f703aa002c2f682e51906082410f86bf18f21a941174021801a0134583800718fa14f40048c7b001600f42bf400d800e07540198b63001600fc024800d160e12a41c486870d0a146435280470f9a31e45e8845f03d63982006c00d004a31e40108d7d0f45009601f803900490086010803316c6003463b8043000e07540048c7b0016011451e867d00a9012601f8025001231ec0068c77073a00cc5b1800708a60124583803918f2011c383841680ab01c404b4039801200044e4803880930e742548ae7082d00e668683b1003600b422f8f3f08721dbc32181b30071011e010800918f6001c22981d5010a0184022868e807f002463d800d18ee0e74003803316c6305427985d90d6e1c341da4039832e3ba4053402598fe003463b800918f600cc5b18007007e3054042845303aa008401c8a571e32009201fc115033a13cc34a86310bb1008604b806b001a31dc4e4802108021e8c641845f07be167c2d18c850b2e0b241618c750dce31a2010c00d00d6008405b803316c631dc021800b00e219fc36084e7035a066c098402194ae31dc0198b630016076463f400d800e07540198b63001600340108bd1008e1f3435286bf00920ad405b803e8093001c0108bd1008e00cc5b18113001231ec22981d5010a002c6c5876b01de31ac75b8a56808f12ac0694021804200340048c7b000e114c0ea8085001627246888a5700b603bc0238c15011207ac0248c8300ba31fc1ed805518f213c41d089b3033201a44e18a3d0a6e146437c83d90b22174431787cb08fd01a60448001056a038c2318c8505920b0c2808c7480bb03bc02d800918f6001c22981d5010a002c000853b0386051c4e1405587b631e46888047182a07dc02a800918f6344452b80ef00b6001c22981d5010a1a3c383874e80ab04840f580890066000415a80e308c6321415e82c9058631ac63a8c691d260cd47a7834b000a1fca024c3f501a5011e52b80ef00662d8c02d800d001231ec003845303aa021400584f30bb21ad435780c50d760ad401fc20306c60b847498c6a804300340108c15011200fc0f580d1001231ec003845303aa00cc5b1800b0002016c01a80ef00e219e433f86f50dd604a436082b5040a038c22f8c790742313c28c8416807f001c0198b6300162f446888a57006a03bc0388679118e034a010c007001231ec0198b6309e619bc068400d80662d8c0cd81a30b7a2c1a003c00918f63204003845118f200347288c76801b3204010800918f6001c2288c7908aa32140068c7f00662d8c01f8a57006a05bc33d8673093a0e741de403f990200840048c7b000e114463c844918fa394463b802503e634cc686402580662d8c63f849d00162f44089806c801b31fc7288c7707fa0092003c02119020034003804918f9001e0038c85004231fc006840914ae011c0038c85004231fc00683e507fa31e4012ca13190500360038c85001a31d40e9802118fe32040048c7b010a00cc5b18001004a295c01a80ef02de00fc33d867f05760b0434286c118d61cf402e809903de2c1c29f8c15053631f40ce83b9162a31da012c007190a003463a8c810002272402a807500d20aec1608c6b0e7a38640198b631902001c6428001001a31d402a807500d20b0439e81ef182a067408a81f317a2074c0108c7f001631f429f840d00e6009203ac0211902018463c8c7f00662d8c7288c77093a1fa2034c00d18ea074c0048c7b010a0004347868500ba39f4583405d8066)))) (q (q (q (ReplayFast.packedGroup 6 0x41c02a86350b3e172c4b083c700be04fc0bd893915360b9c2f8405f80160a0c01286cf0c3a17745ef857d0b8a14a43dc803d12ae06241b340559ab600f418b403f821204345ef4025801614a4331849f007a142c0c68b230cc622645748cc90016149c065866311322ba4294850b093e07b4283805f199e182c2158cd719521264745818d050600f40128dbf062e00fa021ca2f07ce28c201fcd5b0b422a1a012c7eb12c207b40f88899006e2abc0128635168e2092012c5091aea0a8401f400b8086002c2948bdf004a2272021c00b09d61cda012c5290a16117423189da80171b3c29486630a1600940218213034e32a428385ff00161c9c0104043827e009201fc2ad069d009601f803d0a52198c285802513aa152c32f85ff0a0632a478c81e30086019c02a8071935a173427d405593aa0c62021c0250a52152c2ff86630cbe142c2818469019a177a012c055007a14a428581e7004a033406780e50426042c08180fd1c9227940aa889d007a14a4285853709e20c6c2ef89310bfe140c6548cb71e2e287c04f80430eaa01fc5c08b7116e62c945c28b7f170e113c15b81df129100960f3803d0d9e14a401280db05ba11a41b08751043100960f3803f00aa00f4294850b126217fc2818ca91e2e01c4070821900ea009436282ad0b62108a012c529007a1c2c01240718a5224c42ff8ca9007a1b3c331807101c5015601e86cf00aa2d343ca4055821214a4331850b0a96197c2ff82d10a0611a402a403f807a14a4331850b007e141c28181e30bfe1254005893103122b442ef403f8a5200fc01e86630cbe24c42ff8ca903ce01c40398103043206ac50c8a2b084501ce01e85290cc600fc32f81e7126217fc654870b0636027c78c850b00e615843ba822b166620e203ac1a9031501ce294803f0e16142c4de407181c22b440c48ad2807f11a401f85de80ab1b3c294880701b6229c654403f807a198c28580cd01ba00fc5998218807f14a43f1803d013e240201ec6cf0a52198c285803f007a2aec4ea897f007e14a401e82150a16157c10789d30cc61b3c55d865f042e038c2a585ff1952327c00b85f705a2019c4ea85611f2e134c68d855c807b00fc03885290abe198c2858bdf007a01cc4b7865f06b60ca4267805480e700f45ef803f0abe14a428580730196133c02a87b880e701cc5ef803f00e214a4367866312f20ca456189d5072617fc654807501ba0b6c0c285d11726291a03ac529007e1b3c4bc85de80e72f7c03882d11d5100f65ef85290cc601cc05e854b0cbe0b44086803c80e72f7c038803f06521cdc36783590696198c294835b0f5a043448f895709d605046df863500322d5c523403f80e214a42af86630a16038406780df00e62f7c22e847b162e118c01f89d280e7198c17580df019e038403885290abe142c10a89d308ba11a439385670cbe17fc546837706f200ac00b8b6d1a462e4c54340718a52157c36786630a160d240ff807300e201d4040850300ee037c22e846903222f7c32f802b002e12c41bc8b750c5a0ab2041c5c7135d01de03886cf010201da038c0730a52157c3678701030601c41ac8083157e247c04286190639023661f8c3b07d2290a042c529010a1b3c3808073030601c41ac83490cc6157c04187ad157e247c1e68215063a198c285860b0f69021611886cf0a521c04039818300e20d641a486630abe020c3d68abf123e0f3410a89570a1617e42ff898d076613ac0a08621055a18d400c85b28107142c20f84b68103157c28586451a9501de28585290cc6157c03980750a060d24211802d0322327c065852b12f21c7a03ac5ff09322b8c32e4073869214a4331850b1952141c4b784971a0e20fa038c663017a2c5c55f406d88d62dda034cd9306ee2752030c6651c2101762e5815c80b737446d38392809315dc7ee8049163901563ad8eb080a704c406083d1104501361fa8b8c80932e6c2c440479c262d22022c217041e232c2e280e280871d5459a404187f227fa01fc875015600f62ff831e8077097c000403982f60dbc44a40359b522ce2019c7eb1982060402b8dd8804b239c01282f10642174c65040318a22259a012c5c711fd0086507800b8a5224c416e854a801309c41108a86800f09a430e87d6800b09c43a08005000e2ae413c8c66800f09fc13d8a52800b32d453b827d18b10006004803118fa00940028c7700a6295c0038c2100020ffc6f18c7e801300c463e8021004a350c00d803316c6014c52b80071842002c4e48009156218440788b0718d6307c3b28a268013002463d800518ee0e740198b6300a6295c01a8f908063002463d800518ee0e740298a57001603cc1fd8fa2804b001463b805314ae00840048c7b0016117c2358c7d19020fec458803d12aa19e428c89f2800b00841d38d4314f235c40038c211ba200842358c8107b631f464284470b222f4401280050b3500960298a5701e632140048c7b010a31a416187c70e6a32aa002cc85004211ac6408bd103be014c52b803316c600d402d80071842009463a82c9000a0e7c583402581c239ca010c00718423744007cc79000e30840008bd10042009425584a7190231fc1f0819b1afa2c1c664800e804b002463d8c790742114401c800918f631e45e883a108a200840198b63022601840038c21010a002c00089c91716) (ReplayFast.packedGroup 6 0x2cec6d4820100f601e474a86470196005c1598d5f0f7a205a023c0c104be05245ec8bd517a62b740a78bd6806707bc6af4025905a02ac25d88de803f1444012400382f6182c00f85111a96007c3348511000601a42b540038066000c0158517114220d425788f080670c9c00f40038cd2007c28880031ba22ef42b540039b26007c00186690a220094015805d163e182c594891b0c95000e305825117260c4c6c98e2902ae00cc2c28511141236a4334805d163e17d43058aef1f2e0e04666857102ca02444318003016900ce6c98da90a2219a402e8b1f0bea182c06383131652016a00fc01f0066019c01586690822011c02a806d01022d74060813107a2097c63180b3189102064168b7904f209b45038b0516d501b602e88a1106a05cc47d405580ce007c6c983851d2a01b402a85cb1bbe056405f405580ce007c6c984110066011c74a863300aa01644318def0dfe0f7c42c88d904de20b4503406d9b263a541c286690c6e186c036805502c901b674a88630dfe030a023cd930cd2182c6b78251172636a402e815707ba01b41c28b2902ca218c0238793086a030a023c6ff008d01b66c98d6f0cd2094402e83dd0bea10446d48b9302ae182c050805b1be2224c0698a07144a2a841c080d0803f007c3b3405b84ea203c5148052803f019c0368da904ca0d240198d930cd2182c31580c500ba09342c285830bea016c1c28375054a0a6400f80d710c605944af80810c11035e2c28047016a204c215815906720654001405b8cd2182c02d883701a71044050818f1126204c5038a2515422cac068c4f700a5031603682650c16364c31582391b520d2433485b1147e095402780c512c2063c4098ab510760dd44a982ae8143218c0988917140d01b61a4803506921ba44eb82650066019c6c986690c1602845de86191a9a1d9c2a6816501a201b41ba8ab50d5a10444318d1f142607341f78a1f10b2063c46c8249087610bc13782c513c22a9c3c58aaa80db00ac33483930c9601b455e40d196322d5a050cd930cd2028402e8f030c5600ac6c98669151e275441b891b06ea192a050c6191b2619a431b89d50e160dd42f287ab0141029625d84c1131500ce0338d930cd2182c1a585150f9600cc0688f0f04ca02941c2892d0c5a238a068c0330cd200ac30587cb01a21bbc41a406780ce04fa068c8fb11ca30c447840c7827e36fc6858b92818b34ec686843e80ef052403b8a24817305cc482898a80670d2c334828c8057031c0bd802b0cd2186c31b89550b9600cc44188cf00de04bc47a8349006a281c268897a80b305941c28058814f028413582aa8123040402789e9014e10e44eb400382ca218c4138003166e13ba015c9550122097c48d802b15e635c405c402b8122097c015891b12aa031405a8e4b19920342062c0330056024412f891b10022554062813f13ee0fcc5b340c5827e2daa015c02b0066208a015c9550122170c019806f018a097c015880100f62bcc65d8cc9019a040c1348b5f02d605845d9402b825a364c30580d304ce09a4015802f02ae05943a28381110e18ac64b887d1155034e52f816b02c228d46e88a14818b255404880331b260314069813f00de170c3058a0b0c56097c4fb8269024a221c0b240d392aa200403d8e4b19920334134825f01a32da45b583f716c9031e019813e818b25540378033018a227c1a48035027e281c26888be818b255406288011afa01ec725807915e633240658217002e1ef46af8b4a818b25540378091006604fc12f891b13ed02464aa80330cd222140378921110a23443b886d30cee04bc4aa813f12fa13440488a0702ee265c66481f703f625ac28685711339016602c8a4e817f059441a40bd88ea2512019c7670066019e1a58515115500ce1a58b0d006625ac2e580bf10ce25540378d9308fe2554334860b0fb602f46be80671c9601e41bb8037002e004205ec0bd133502fe23f8955069600d4433806f12e602f626b8475155500ce1a5860b0b22255405e87670b9e008c05f8035062601bc0e482670065030e1d28d71080502fe05e85910696182c0118035062610440e4826704be297a05ec34b0cd223d414688ec806711fc12f88630b2200ca05ccc0d146502de3168dbe816b223452c83ff07e6321a059c3dd07be00bc4f540b1843a18cc1c740ab82922cb2051c61f0016035a04cc55b08ed016605081670132058402c40a1923a2d544fa409982ce3e9204bc59f1c9e1c2a01fc2d1128500ce5198d7111b1008642a817b109a214401080331032202c42540338cc6144c599882e80432154010885102f6212c4f688191092008c41740278aee172c46580330b1600fc0138d86812b00cc66040938a262cca046ca3b011902463e887288117022c050408f8bea2d12042c00b159502060918156801b042c006407f8a1a1e9a03bc06b0f5101d62b18a9680e7172c19f40679d2a084403d40338b960dfc2bc803280bf29ec52440559bbe056201fc61b0b962c6c2c5403d97460fec5ca40259afa01ec40084448043240c17d893313161934427400b8042002c27585268043002c331803d0a520a0c36785c50bba0094071803f00aa1874010849f0e3a040c3d8860b0b2e0c5c3058d5b0be616842cc8961092e0b6451f8a8680ab1b3c00585c50506177401280e3007e149c01e8bdf0afa)) (q (ReplayFast.packedGroup 6 0x262455f89df048e0aac159809d157a2b3a03fc9df122501860bd8061017201fc2e3861280ff19942868d4b108a17e42fb807f0a0a19744dd8abd05da3c740c387ec8173028c47e406186ae0d041a1861f063a018424640b78bde05ea051c6650c1a1f6c05140b58c3e13e2051c00b0c3e13a409f861f0146232418e8b8281672e645008407173d02c61478d7d12c502b62e5861b15bd02ae29b88b3120e215c05c89368153186450e40a787ea0f9c54c40a58a2211da050cda91002163204cc24d10120c32036c61d0c8e15dc2c4809900da0c342c68eb70cca28dc66080a1014a236a04cc66506f20424402865b0dd23a02036c61d0aee163428883bb0b1216ec660864711961834053809900d9029e30e8577014216342c48eb70cca28dc052c61d0cca1c6c2da83750b42196a050c60d0ae501b6452806d11d622e426a898a813301dc158406d914a189c47b82ef11e5001e04c800700d902661a485fb1a9618142c686650c02181c16b80990876234c15840999aaa090c182406d8c0a123a003ccc10cca001c0368352800f181c2fd88cb000e02642ed834919821ba430082ab05da0c7440a409986921ba433286050c02196c2dc89bb0dce0d6c2358968812f1fcc5a340918a5a0362047c7f116e9020e0f681ef13a9020631a82d880ef1fd43be829680b301644d3406981922b0202cc06f0c321fbc56f83170b96246c02c803b1115016648d805912b220dc25986610c322a3c040806880df05ec001895900de222443f8027111620dc2e483d11116246c12f808e80df020c4c08133132a000c259895900de0bec0a480768107000c0138082811f000431a8c928107256441b84b30cc21864547891b010225dc02c89970b9201bc099863504be2dbc7258a6081030bec0a4808102663294355881c8103260c12f83d117a901de652817480e3000c3f7406d863a2b62034c03b1249019e099830880c3186418e80250cca187405880010bee192430c861d00c2097c04140618a1a186430e825f135e259c02ec2471ace05ea012c6650c3a02c41c886191ba201c4332861d0162186402e866500c228641c7861d0722083c6e88215021202c44b3823b1c1a0094033809909722102033c1090c3a0bcc6f78d6f05a210941ca865f097234b42a98b2080c3187433280b10c3a186402e85c70c3218742e8883080bb00ec4d740598076265a02acaa910760d0c19d404786920ac2012c1950326005c012403589ce000a019c5a1164d00ae5b98bdb02be29aa012c4c913820cf2008c30b02f500260de86408007002443b80470cd2186c31b80090b4e000c019847f00ba2452004c0090cd2011c02e8da900060f1c30d8637006611fc2d8808e80130154019800900b201e403d8201002e032c012834b102200d400840258cd2011c02c802b19760154019805d000621ac030806d0049018602c807b019a01e400c82011d2a00241568061052d016633480470c362a3c6c980470cd20174001805500b221aa004c0550cd2011c001803308fe01741e38d93082235f4004837500ce055c02c806880cf00cc0238d7d000619a423f805d078e186c31b802d011d01566c98669008e017405b8e4b1b66000c019847f078e1044033800900aa0dd4034c8630e562e241878a3280cf19a4023805d0066392c001847f078e019c0c7896080ab364c334804700ba02dc725802b1b6600cc2088009070a01da023c0551c9600ac02a80131992200448d80330102029465d8d7d00d2011c055406980aa00cc0348201069618646be8811038235340f78d1b156a20ec00b87fa80d30d2c02a86191afa2aa44ea80691c9a1fea040c0550066000c40080791b523324009841110c600641338b5f1066332474a8c6504da32c202ac033000600ac334892b082211fc0bd8091131601544318833012e224202ac63b02661c5c36b805512b6185c17d875880ab01544e68bfb01010246334802b000600cc0bd841108fe0244431883310da025e12f83d1192a019c67b409185f6185c23f81491102024412f83150db232944a74091817a253460081331b662e82047c961012e063a040c05d07ba214a033c0b30c36169c31b4033864e000c01981591ba22ef406580df090615a2019c669006601743d58003006619a402e886b027e2584033802a8067000c0158033002602cc6b88c0d0102023c431825f1465023e09f84cd1169020609f80c110da015402d4033827e000c0158033018221b402d8067898a02aa02dc90f120a253202ac06f098a281a019cd93027e000c015803308e2332402a806710c6016c1e885c30776090c205826704be130c4108b6714b62c244d8822d03460e1461240679b2600cc664813f0c1605941c0856480b73324001886304be02d456b826880ab364c664813f00062d3c08085bd01520064133805910c6097c05a40339b2604fc001802b006635f402a818f10c604c40b2838507022d6405380ac80ab35f409f82431dae099c07f864b1362016a019cd93027e000c015866900aa3554400824304ce019c43180c307a223644d88303104e0e144db85b5006615a2033cd931002000c0b28059070a26c45144055827e0154040813f005617d403340819b2604fc02a802b0102063c02c808f11ba24144744081827e0154015807b019a09a4033c047160101563348863031e) (ReplayFast.packedGroup 6 0xf6c6868a130b52161c2d84039808220dc2e28e3d0fd6004402088370b8a00e2020c6190082154c2a580470cd60d1403a404780820044333855b00b2002c30c80a5004207fc02940418022199c0208513069a01645d640418022199c0208059009e0aa4152829f0a22152454880cf0c32152c0108011006226c40338d750b6e2272020c011001618640528021008200c40238057804e02b2020c0110016186405280210082014e0188047878e015c5a085110881010609f8011001618640528021114600c42c28025018216fc195816300a6130a008c00b0082011c067810d01fe004428882b9010100460388041008e03fc084810505da033c06580771a86398401689cd0022144c57640118016064c3c08635002101de03880210082011c07f810d02120414065866700620f1c1218d55161e330404982cd02aa017c464802480bf00840188635137e017c00780d500a629f2023c041007e011c00182f6808f010430c8021008e191c28885490ab21c2c03b846d00f62d3401882c70152090c40d40778c8e1ba401f86191586371c0714047807e025417b40358016186401a84428083002c30c866700820ab4597809901221c2c3f1807f08c601dc2b68aa9008d01fe3d98041165e1864156809901221c2c2a5800b00fe2b0c3ce89dd06be26e4241844300fa02ca048c00b0a5e024204cc0cd00822cbc156800b0c32199c02e807680830104038407f81c6286c51640418132144c28885490ab21f8c0208021075a002c30c86670cb2018c0188051078e023c5df4041813215642898511075a002c33385c519820f1c03f403d807a2bdc0208a04807b00f4505409980e235f430c866700ba025456f8635013102ce30c831715be02662c98a86811f18d4543407f80421864018808f00fe028a047c021006220dc30c808f0166026405ac6350b4e2a1a059c5df0b3e1dfc13840b18a9e0404522848280ff0d142aa4035806a01fa004c035001102ae01a80b8815300d45a14077806a01da002c0350009012601a8048814b00d411c40a3806a263204fc0351e75018e01a8062813300d41454097806a0bfa04ac0351a95019601a8064811f00d42cb408b806a12b2040c0351c4501be01a8b1280db00d462b4067806a3a7a030c0351615017601a8ee880b700d43dd4059806a38fa01dc0350c11008e01a8312800f001c011893c800f01bc0034023934e001c1b187ef000e198401d88f70126139a003c05d000e25c401d89a9004623e201dc05b0076018402c8896807700ec04f405b92b201b402d800d1251016e02d826300da00ec040893f111e261c0fc80668103136c0a5805b80da22a446b84db00b61894460406d80b20182033c0670d5629b2030c9a311aa00ec0308909015604d436a893a80c32354030817b03fa01b43688a0d130901b6372873b06d20d444ac89d508ea1512030c03b00bb027c4d5405b825e04cc460405593f6004c4008cc913c500ee003806f135201bc00388f900de001c4b8806f000e24a446b803b014a26944c386d5133100ee09a8986806b00d4306860b081d00e62d88d42806b182c18e4021806a00e4010809512c100d601a803a808f2264457403b8042164448d8317007500d601085910c16000c2e08035062604c409f891b04be00ec31a8b6e806b00d4010403992aa016c431402192ca00844758961128e029404f402191d625844b2895d128e008c45d8021129d00963fb8ae5016500864f6817a80231c6c06a881e801b001c04f400996321d32000c61900022aa400185530006186401c873e800308040238021001a000c00885530c32182c332891b05022ef40008acd004a015456d8657186e2bec11f80090055015644c8619019a03847c38814808f000c01085530073199431a80a880630204276402193aa000c1b988ab0ab6139a008c8990cca232c008870b13aa176c1b98f3d06ee00846ad85f30206042c2cf8a8112c100964198a69193900860718777065100467058002801309cc54440078072028c0038a4d0062171c02e4007800e009401c80a30692002412380b0801324640bd40078972002404583590146001c6dc824706f20dd41a880250692187c0238011025a070404b81790042358c0bd4011800e171c31387530da2091c008404780c2022c0048665000e009402a8a3706b236e41bc837506b6187c2728159162230645418be9186605c40738af10ed9001e01c8055004a00243328061061a18e451b80070c3e2742003c039061a18e405182ed149a0184421804700da001c05b857b044d002604580250072028c526834900120c3415582b30876023a004c61f0cca028c1a483970072028c125808b00aa0094526866506ee0264004895318150266012808b014600e4125834906b60d645ba82af1a8e285a045c0a300aa199401c8a4d00c2187c55b831d0479015601c861f0c3a17f402a85d10b0d015601c85fd0c3a02dc2c2861f0b8e139426c80b4804b028c1a480610c3e0d5c02a831d0049015601c80a306ae19941a4806115522adc41d8055155a35346d681ef0c0a0cf404c808b04761c6205ccb9304720b2c3c240b78c3e123a051c4b90b8e00e44778639016d02761a5897519dd01fe45e842680c3028c00580611312259c123807e80c3028c005806101720d2429985310cca14340bd8f6f118a))) (q (q (ReplayFast.packedGroup 5 0xdb421e4019827e20b40124005800a00646ad83c5001e002c30c8667003e0124031801d014a093a00ec27115b60dd4178401980e20004728813f0aa6001c00586190b9616142c0832b0142018c02f400580e200040038021001e088c3f58d951cb200c2000c32b0c32152c003800f0cce006440080010b5a0f1c288856d1d32001418b883511ce00aa002c0070cce006400083c70a2215b43cd86190a9601141bb894a800301c400c880106561c2c2ea86190a96001c005866700ae35c4004801d15521c04335806f027e2bbc0008e631aaa15b402f887d1ab60dd4002401d8016199c30c805700120064400800f15be0c5c178814c803301c438580070042003c33380190c6a284c16c806b1c96080402a879f10590066038832b0e1618642a580070042003c00586671ab62b7c554870106ee28dc00e80190061007623680a2803304fc0108d7d00261ef41f688170292227a003c019000e27bc09f40198016001c03889cd1a6234342a7870b08c6186433380190c0a007404581811139007609f84630a9e152c2ac8561003a046c1db855900b6008c0df8e490886120a00ec13f0a96002c0428ead076e02742218ad48033018401d814100320c12003c01d00e2153c38584630fc618642a585610042003c0058007006611f401b8087162a35f466b857d1c4227bc0418041014620d45a3863502c6023401c840102d20132019c61900e2153c3858463003a00cc2ac8561016200d40e540418fd6227201cc039008213cc0214041814e2a8a01cca9307ce2a7201bc1c1006e02242be4035868e02ea019c6df158604045dc401d80e2003c259800b105a00cc123801d02f61ff4245401d8c32003c00e80710a9e152c38580391992369c2b081630bd2216a019c00f00e2153c3858463006a20d447a898f120a238200ec0710a9e1c2c007863514260074019403988c60434194869280670084664882d15350076038854f0c6a1c2c231800f1a2200cc6f8801d079600d6660889c803b01c431a854f0e16006400e40339a221c2c0178cdb003b01940198a868023002c30c80831abe02145208192801f01c40088da90022002c30c80a50cce00e42a785610ab2152c02c8041006a007423b805d146e04fc1958d89015a0c5c5a3800f0e36209a00ec011007215842ac866700b200d409f800b0a9e186402080a50042011c00e8635131e0cac5a3817b105204d454d40478ab22d0404f805d060900d61a68bac803b1eac09f80110072153c0208021003a282c5ca83e9173d007630c80390a9e152c33380110ab21c2c2318059003a017401a401d9aea04fc00e8ccf00d2203a020c70b106e) (ReplayFast.packedGroup 4 0x35f4007800500123d94066800a80130024002807118263554000855300220702005c071000a0f1c12180150002154c296852f000e003c30c80e300160bc4087805100ce02b412788a3011e2182005c005078e002460986190cce2ee4013854300a202a2004c071000200146aa815b18260f1c7288553000e003c00586670012033400e801f100235bc00c401f815e200457e401d819a02bc1e38c130792398c025810f05e2006630c802700c6017c00e8d5a801301c40008553000a001c0078d5500163944333807d02b60f1c60980210c32060400480191362017a002c007001e0014066801f004605f469780230002002c1514023803e01c400380010a9200840078223087a365469d8030803f007c038800700422cf41118d3b1afa00c200fc6190046025c4f7801f00a206fc0d9802500de0f2a012c005019a199c003879b0002003c03e8e51007e002c30c832b03020024012831701562a1a012c12b1589007e000800700161062002c0070f360004296852f0016038c002809b08310016003879b000214bc29680e3000a009403886350002152429680070042003c128801f0066396471e8d3b087e03fc05a4033827e20b44df4025800a01c409f80010a9214b40038021003e00ac72887ab004900ae09f87ab0079007e005880100f2)) (q (ReplayFast.packedGroup 3 0xc18b400189ce00040024003800a000c00084e6800b00340bd82fb1342264c3268896800301c4010800700120014018800b000a00040078e4f005e006c1d880110c32093c138877f00da1ab2008c0710002393c00d802f1cb2002c002800f0c6a172c2d38253150d002e00280090002001c03880210062002c0148e4e801700fc000852f0a5a038c07f8005001201c42a980070042003c0188e591c9e00bc016801b139a00440e0800b0056093c039400b80e200040048005000e00840188e4f139a003c31a882d0fb900160388d7d001200140008553000e0084007801300f2392c00b801103821ef444d40098012) (ReplayFast.packedGroup 0 0x600046c980048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27433 : (runProg 6 (evenMask 217) (s27433,get4 s27433 0) p27433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27433 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4592 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z777,Z6741,Z777,Z777⟩,⟨Z1834,Z7283,Z1834,Z1834⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z6843 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2078 u100 100),(R Z7594 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3359⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z6941,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z7844,Z2339,Z2339⟩,Z3656⟩,⟨⟨Z625,(R (R Z5762 u50 50) u106 106),Z625,Z625⟩,⟨Z1644,(R Z7132 u28 28),Z1644,Z1644⟩,Z2589,(R (R Z4008 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4741 u76 76) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z809 u76 76),Z6758,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1919,(R Z7413 u28 28),Z1919,Z1919⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z291,(R (R Z4931 u22 22) u50 50),Z291,Z291⟩,⟨Z1110,Z6865,Z1110,Z1110⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7695 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u65 Z424 65),(R (R Z5385 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7041,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2425 u63 63),Z3722⟩,⟨⟨Z657,(R (R (R Z5812 u53 53) u107 107) u117 117),Z657,Z657⟩,⟨(R u1 Z1672 1),Z7163,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2646,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4793 u50 50) u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z6789,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1974 u118 118),Z7479,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z315 7),(R Z5013 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z6887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,(R Z7748 u28 28),Z2249,Z2249⟩,Z3472⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z5653 u38 38) u100 100) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1499 u125 125),Z7068,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2475 u46 46) u64 64),Z3763⟩,⟨⟨Z699,Z6142,Z699,Z699⟩,⟨(R (R Z1738 u38 38) u50 50),Z7198,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u56 (R u20 Z2673 20) 56),(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4842 u76 76) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z6816,Z956,Z956⟩,⟨(R u71 Z2012 71),Z7547,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1187 20),Z6909,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2267,Z7780,Z2267,Z2267⟩,Z3591⟩,⟨⟨Z550,(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),Z550,Z550⟩,⟨(R Z1600 u91 91),Z7096,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2498,Z3868⟩,⟨⟨(R u7 Z725 7),Z6715,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),Z7244,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u56 (R u54 Z2881 54) 56),(R (R Z4408 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4614 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,Z6745,Z783,Z783⟩,⟨Z1838,Z7294,Z1838,Z1838⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4877 u50 50) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z6847 u28 28),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7607,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3376⟩,⟨⟨(R u71 Z368 71),(R Z5344 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6964,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2346 u125 125),Z3665⟩,⟨⟨Z635,(R (R Z5768 u50 50) u106 106),Z635,Z635⟩,⟨Z1651,Z7138,Z1651,Z1651⟩,(R Z2608 u118 118),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z6762,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1951,Z7419,Z1951,Z1951⟩,Z3102⟩,⟨⟨Z295,(R Z4944 u90 90),Z295,Z295⟩,⟨Z1119,Z6872,Z1119,Z1119⟩,⟨Z2202,Z7709,Z2202,Z2202⟩,Z3430⟩,⟨⟨(R u65 Z431 65),(R Z5395 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7046,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u127 Z2430 127),Z3733⟩,⟨⟨Z680,(R Z5826 u50 50),Z680,Z680⟩,⟨(R u65 Z1692 65),Z7173,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2651,Z4094⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4815 u38 38) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z878 20),(R Z6796 u28 28),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u7 Z1981 7),Z7497,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z6891 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,(R Z7752 u28 28),Z2253,Z2253⟩,Z3519⟩,⟨⟨(R u27 Z503 27),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u126 Z1541 126),Z7073,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2481,Z3833⟩,⟨⟨Z703,(R Z6410 u28 28),Z703,Z703⟩,⟨(R (R Z1760 u100 100) u106 106),Z7204,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u56 (R u20 Z2685 20) 56),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4852 u38 38) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z6827,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R Z7568 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5248 u22 22) u100 100) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1202 56),Z6918,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z7799,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3619⟩,⟨⟨Z557,(R (R Z5717 u38 38) u107 107),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7102,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2502,Z3898⟩,⟨⟨(R u71 Z740 71),Z6726,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,(R Z7253 u28 28),Z1822,Z1822⟩,(R u56 (R u54 Z2891 54) 56),(R (R Z4473 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4696 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,Z6749,Z798,Z798⟩,⟨Z1844,Z7302,Z1844,Z1844⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z268 u22 22),(R Z4884 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1070,Z6856,Z1070,Z1070⟩,⟨(R u57 Z2095 57),Z7614,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨Z387,(R (R (R (R Z5359 u53 53) u90 90) u100 100) u117 117),Z387,Z387⟩,⟨(R u27 Z1361 27),(R Z6997 u28 28),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u126 Z2388 126),Z3690⟩,⟨⟨Z646,(R (R Z5777 u50 50) u106 106),Z646,Z646⟩,⟨Z1655,Z7148,Z1655,Z1655⟩,Z2613,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z830 1),Z6772,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1957,(R Z7446 u28 28),Z1957,Z1957⟩,Z3115⟩,⟨⟨(R u7 Z302 7),(R Z4950 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1127 u118 118),Z6878,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2213,Z7723,Z2213,Z2213⟩,Z3443⟩,⟨⟨Z453,(R (R (R Z5413 u53 53) u90 90) u117 117),Z453,Z453⟩,⟨Z1484,Z7054,Z1484,Z1484⟩,(R u127 Z2441 127),Z3752⟩,⟨⟨Z684,Z5958,Z684,Z684⟩,⟨(R u65 Z1700 65),Z7185,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2661,(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4820 u50 50) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z6804,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z7515,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z324 71),(R Z5024 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z6895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2257,(R Z7761 u28 28),Z2257,Z2257⟩,Z3564⟩,⟨⟨Z515,(R (R Z5670 u100 100) u106 106),Z515,Z515⟩,⟨Z1553,Z7078,Z1553,Z1553⟩,Z2486,Z3858⟩,⟨⟨(R u7 Z710 7),(R Z6542 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z7217 u28 28),Z1773,Z1773⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z4297 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4859 u76 76) u106 106) u107 107),Z163,Z163⟩,⟨(R u20 Z974 20),Z6834,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2030,Z7584,Z2030,Z2030⟩,Z3321⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6925,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2295,Z7810,Z2295,Z2295⟩,Z3635⟩,⟨⟨(R Z567 u28 28),(R Z5730 u38 38),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1634,(R Z7108 u28 28),Z1634,Z1634⟩,Z2506,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z748 71),Z6732,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,Z7266,Z1826,Z1826⟩,(R u57 Z2941 57),(R (R (R Z4498 u53 53) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4737 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z805 u76 76),Z6753,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1898,(R Z7358 u28 28),Z1898,Z1898⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z287,(R (R Z4921 u22 22) u90 90),Z287,Z287⟩,⟨Z1103,Z6860,Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z7689 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z7027,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2402,Z3708⟩,⟨⟨Z651,(R Z5794 u107 107),Z651,Z651⟩,⟨Z1659,Z7153,Z1659,Z1659⟩,Z2640,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4782 u22 22) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z6783 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1965,Z7461,Z1965,Z1965⟩,Z3119⟩,⟨⟨(R u7 Z306 7),(R Z4995 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z6883,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R Z7739 u28 28),Z2245,Z2245⟩,Z3451⟩,⟨⟨Z462,(R (R (R Z5613 u53 53) u106 106) u117 117),Z462,Z462⟩,⟨(R Z1495 u125 125),Z7061,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2459,Z3757⟩,⟨⟨Z691,Z6002,Z691,Z691⟩,⟨Z1706,Z7193,Z1706,Z1706⟩,Z2665,(R Z4228 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4834 u53 53) u76 76) u117 117),Z88,Z88⟩,⟨(R (R Z916 u84 84) u90 90),Z6810,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z7521,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u71 Z328 71),Z5040,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z6899,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,Z7772,Z2261,Z2261⟩,Z3574⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z5683 u53 53) u100 100) u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1588 127),Z7088,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2491,Z3862⟩,⟨⟨(R u7 Z719 7),Z6614,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z7223,Z1791,Z1791⟩,(R (R Z2851 u53 53) u63 63),(R Z4380 u38 38)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4863 u76 76) u106 106),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z982 20),(R Z6839 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2052 u38 38),(R Z7590 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3351⟩,⟨⟨(R u7 Z344 7),(R Z5290 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6933,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7825,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3645⟩,⟨⟨Z599,(R (R Z5754 u106 106) u107 107),Z599,Z599⟩,⟨Z1640,Z7124,Z1640,Z1640⟩,(R u121 Z2541 121),(R Z3994 u76 76)⟩,⟨⟨Z770,Z6737,Z770,Z770⟩,⟨Z1830,Z7273,Z1830,Z1830⟩,(R u121 Z2952 121),(R (R Z4554 u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4594 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z6742,Z779,Z779⟩,⟨Z1835,Z7285,Z1835,Z1835⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4870 u50 50) u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z6844 u28 28),Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7595 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z365 71),(R Z5333 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z6942,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2342 u125 125),Z3658⟩,⟨⟨Z629,(R Z5763 u106 106),Z629,Z629⟩,⟨Z1646,(R Z7133 u28 28),Z1646,Z1646⟩,Z2590,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4742 u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z810 u76 76),Z6759,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1920 u117 117),Z7415,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z292,(R (R (R Z4933 u22 22) u53 53) u117 117),Z292,Z292⟩,⟨Z1113,Z6866,Z1113,Z1113⟩,⟨Z2194,Z7705,Z2194,Z2194⟩,Z3424⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z7042,Z1447,Z1447⟩,(R Z2426 u63 63),Z3725⟩,⟨⟨Z663,(R (R Z5819 u53 53) u117 117),Z663,Z663⟩,⟨(R u1 Z1674 1),Z7165,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2647,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4794 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z6791,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1975 u118 118),Z7490,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z316 7),(R Z5014 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z6888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,(R Z7749 u28 28),Z2250,Z2250⟩,Z3475⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5654 u38 38) u100 100) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1530 126),Z7069,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2477 u46 46) u64 64),Z3823⟩,⟨⟨Z700,Z6202,Z700,Z700⟩,⟨Z1744,Z7199,Z1744,Z1744⟩,(R u20 Z2676 20),(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z6819 u28 28),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2013 71),Z7548,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z6910,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2268,Z7787,Z2268,Z2268⟩,Z3613⟩,⟨⟨Z551,(R (R Z5696 u50 50) u100 100),Z551,Z551⟩,⟨Z1606,(R Z7097 u28 28),Z1606,Z1606⟩,Z2499,Z3875⟩,⟨⟨(R u71 Z733 71),Z6716,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R Z7249 u28 28),Z1819,Z1819⟩,(R u56 Z2884 56),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4650 u50 50),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z787,Z6746,Z787,Z787⟩,⟨Z1839,(R Z7297 u28 28),Z1839,Z1839⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4878 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z6849,Z1051,Z1051⟩,⟨Z2083,Z7608,Z2083,Z2083⟩,Z3380⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6984,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2377 126),Z3666⟩,⟨⟨Z637,(R (R (R Z5770 u53 53) u106 106) u117 117),Z637,Z637⟩,⟨Z1652,Z7143,Z1652,Z1652⟩,Z2610,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4749 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z6764,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1952,Z7436,Z1952,Z1952⟩,Z3106⟩,⟨⟨Z296,(R (R Z4946 u50 50) u90 90),Z296,Z296⟩,⟨(R Z1124 u118 118),Z6874,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2207,Z7713,Z2207,Z2207⟩,Z3433⟩,⟨⟨Z436,(R (R (R Z5399 u53 53) u90 90) u117 117),Z436,Z436⟩,⟨Z1475,Z7048,Z1475,Z1475⟩,Z2431,Z3735⟩,⟨⟨Z681,(R (R Z5833 u53 53) u117 117),Z681,Z681⟩,⟨(R u65 Z1694 65),Z7180,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2656,(R (R Z4192 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4816 u76 76) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z6799,Z897,Z897⟩,⟨(R u7 Z1984 7),Z7499,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u71 Z320 71),(R Z5019 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z6892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,(R Z7755 u28 28),Z2254,Z2254⟩,Z3524⟩,⟨⟨Z506,(R (R Z5665 u100 100) u106 106),Z506,Z506⟩,⟨(R u126 Z1542 126),Z7074,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2482,Z3835⟩,⟨⟨Z704,Z6422,Z704,Z704⟩,⟨(R (R Z1762 u100 100) u106 106),Z7210,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2694,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4853 u38 38) u50 50) u76 76),Z141,Z141⟩,⟨(R Z969 u91 91),(R Z6829 u28 28),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2021 71),(R Z7578 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z6919,Z1210,Z1210⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),Z7801,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107)⟩,Z3620⟩,⟨⟨Z559,(R (R Z5720 u38 38) u107 107),Z559,Z559⟩,⟨(R (R Z1630 u30 30) u64 64),Z7103,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2503,(R Z3931 u38 38)⟩,⟨⟨(R u71 Z742 71),Z6727,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R Z7255 u28 28),Z1823,Z1823⟩,(R u56 (R u54 Z2894 54) 56),(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z6750,Z799,Z799⟩,⟨Z1871,Z7303,Z1871,Z1871⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4885 u53 53) u76 76) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1072 u117 117),Z6857,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2100 57),Z7616,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u27 Z1364 27) u28 28),Z7009,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,(R u126 Z2390 126),Z3691⟩,⟨⟨Z647,(R (R (R Z5784 u53 53) u106 106) u117 117),Z647,Z647⟩,⟨Z1656,Z7149,Z1656,Z1656⟩,Z2623,(R (R (R Z4036 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4776 u22 22) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z6775,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1959,(R Z7449 u28 28),Z1959,Z1959⟩,Z3116⟩,⟨⟨(R u7 Z303 7),(R Z4981 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1128 u118 118),Z6879,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2242,Z7727,Z2242,Z2242⟩,Z3445⟩,⟨⟨Z456,(R Z5552 u107 107),Z456,Z456⟩,⟨Z1485,Z7055,Z1485,Z1485⟩,(R u127 Z2443 127),Z3753⟩,⟨⟨Z686,Z5962,Z686,Z686⟩,⟨(R u65 Z1701 65),Z7189,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2662,(R (R Z4220 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4822 u53 53) u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),Z6805,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z7517,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z325 71),(R Z5027 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z6896,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,(R Z7764 u28 28),Z2258,Z2258⟩,Z3569⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5673 u100 100) u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u27 Z1554 27),Z7080,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2487,Z3859⟩,⟨⟨(R u7 Z713 7),(R Z6562 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,Z7219,Z1787,Z1787⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4860 u76 76) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z976 20),Z6835,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u56 Z2038 56),Z7586,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3327⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6927,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,Z7812,Z2310,Z2310⟩,Z3641⟩,⟨⟨(R Z569 u28 28),(R (R Z5732 u38 38) u50 50),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1635,(R Z7118 u28 28),Z1635,Z1635⟩,Z2507,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨(R u71 Z749 71),Z6733,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z7267,Z1827,Z1827⟩,(R u57 Z2947 57),(R (R (R Z4500 u53 53) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4738 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z806 u76 76),(R Z6754 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1899,Z7378,Z1899,Z1899⟩,(R u121 Z3046 121)⟩,⟨⟨Z288,(R (R Z4926 u22 22) u38 38),Z288,Z288⟩,⟨Z1105,Z6861,Z1105,Z1105⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7690 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3413⟩,⟨⟨(R u65 Z418 65),(R (R Z5377 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z7037,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2408,Z3713⟩,⟨⟨Z652,(R (R Z5796 u50 50) u107 107),Z652,Z652⟩,⟨(R u1 Z1663 1),Z7154,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2642,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z6785,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,Z7466,Z1968,Z1968⟩,Z3120⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z6884,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2246,(R Z7741 u28 28),Z2246,Z2246⟩,Z3469⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5617 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),Z7063,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2461,Z3759⟩,⟨⟨Z692,Z6014,Z692,Z692⟩,⟨Z1712,Z7194,Z1712,Z1712⟩,Z2666,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4838 u38 38) u76 76) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 (R u20 Z919 20) 27),Z6811,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u7 Z1997 7),(R Z7524 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u71 Z329 71),(R (R Z5052 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z6900,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2262,Z7773,Z2262,Z2262⟩,Z3575⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5688 u100 100),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u127 Z1589 127),Z7090,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2493,Z3863⟩,⟨⟨(R u7 Z720 7),Z6638,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7238 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u127 Z2868 127),(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z983 20),(R Z6840 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2058,(R Z7591 u28 28),Z2058,Z2058⟩,Z3352⟩,⟨⟨(R u71 Z361 71),(R (R Z5292 u22 22) u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6936 u28 28),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2332,Z7828,Z2332,Z2332⟩,Z3647⟩,⟨⟨Z609,(R (R (R Z5755 u50 50) u106 106) u107 107),Z609,Z609⟩,⟨Z1641,Z7126,Z1641,Z1641⟩,(R u121 Z2542 121),(R Z3996 u76 76)⟩,⟨⟨Z771,(R Z6738 u28 28),Z771,Z771⟩,⟨Z1831,Z7275,Z1831,Z1831⟩,(R u121 Z2953 121),(R (R Z4556 u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4596 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,Z6743,Z780,Z780⟩,⟨Z1836,Z7288,Z1836,Z1836⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4871 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u22 22),(R Z6845 u28 28),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2080 u120 120),(R Z7596 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3373⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6952,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R Z2344 u125 125),Z3661⟩,⟨⟨Z631,(R (R (R Z5764 u53 53) u106 106) u117 117),Z631,Z631⟩,⟨Z1649,(R Z7134 u28 28),Z1649,Z1649⟩,Z2602,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4745 u50 50) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,Z6760,Z811,Z811⟩,⟨(R Z1921 u117 117),Z7416,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z293,(R Z4935 u22 22),Z293,Z293⟩,⟨Z1114,Z6867,Z1114,Z1114⟩,⟨Z2196,Z7707,Z2196,Z2196⟩,Z3425⟩,⟨⟨(R u65 Z428 65),(R Z5392 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z7043 u28 28),Z1461,Z1461⟩,(R Z2427 u63 63),Z3726⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5821,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),Z7168,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2648,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z6793,Z859,Z859⟩,⟨(R Z1976 u118 118),(R Z7491 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z5015 u50 50) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z6889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,(R Z7750 u28 28),Z2251,Z2251⟩,Z3512⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5658 u38 38) u100 100),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),Z7071,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2478 u46 46) u64 64),Z3824⟩,⟨⟨Z701,Z6206,Z701,Z701⟩,⟨Z1757,Z7200,Z1757,Z1757⟩,(R u56 Z2683 56),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4847 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z6822,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),Z7557,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z334,(R (R Z5229 u22 22) u50 50),Z334,Z334⟩,⟨(R u56 Z1191 56),Z6912,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z7797,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,Z3615⟩,⟨⟨Z553,(R (R (R Z5703 u53 53) u100 100) u117 117),Z553,Z553⟩,⟨Z1614,Z7099,Z1614,Z1614⟩,Z2500,Z3881⟩,⟨⟨(R u71 Z736 71),(R Z6721 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,(R Z7250 u28 28),Z1820,Z1820⟩,(R u56 Z2885 56),(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4654,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,Z6747,Z788,Z788⟩,⟨Z1842,Z7299,Z1842,Z1842⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4879 u53 53) u76 76) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z6851,Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z7609,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u27 Z1355 27),Z6985,(R u27 Z1355 27),(R u27 Z1355 27)⟩,(R u126 Z2382 126),Z3670⟩,⟨⟨Z641,(R Z5772 u106 106),Z641,Z641⟩,⟨Z1653,Z7145,Z1653,Z1653⟩,(R Z2611 u118 118),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4768 u22 22) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z6769 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1954,Z7437,Z1954,Z1954⟩,Z3107⟩,⟨⟨Z297,(R Z4947 u90 90),Z297,Z297⟩,⟨(R Z1125 u118 118),Z6875,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2208,Z7714,Z2208,Z2208⟩,Z3437⟩,⟨⟨Z440,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),Z440,Z440⟩,⟨Z1476,Z7049,Z1476,Z1476⟩,(R u127 Z2435 127),Z3737⟩,⟨⟨Z682,(R Z5855 u50 50),Z682,Z682⟩,⟨(R u65 Z1695 65),Z7181,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658,(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4817 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z6801,Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z7512 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u71 Z321 71),(R Z5022 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z6893,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2255,(R Z7757 u28 28),Z2255,Z2255⟩,Z3525⟩,⟨⟨(R u27 Z509 27),(R (R Z5667 u100 100) u106 106),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u126 Z1546 126),Z7075,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2484,Z3837⟩,⟨⟨Z705,Z6502,Z705,Z705⟩,⟨(R (R Z1764 u100 100) u106 106),Z7211,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R (R Z2714 u84 84) u120 120),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4854 u38 38) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z971 20),Z6831,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2022 71),Z7581,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3317⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5259 u22 22) u38 38) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z6922 u28 28),Z1222,Z1222⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7808,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3632⟩,⟨⟨Z561,(R (R Z5723 u38 38) u107 107),Z561,Z561⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7104,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2504,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z745 71),Z6729,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,Z7262,Z1824,Z1824⟩,(R u56 Z2897 56),(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4716 u53 53) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,Z6751,Z800,Z800⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7322 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1073 u117 117),Z6858,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2102 57),Z7623,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3388⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u27 Z1365 27) u28 28),Z7017,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,(R u126 Z2394 126),Z3696⟩,⟨⟨Z649,(R (R Z5790 u50 50) u107 107),Z649,Z649⟩,⟨Z1657,Z7150,Z1657,Z1657⟩,Z2630,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z6780,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1961,(R Z7451 u28 28),Z1961,Z1961⟩,Z3117⟩,⟨⟨(R u7 Z304 7),(R (R Z4991 u38 38) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z6880,Z1129,Z1129⟩,⟨Z2243,Z7732,Z2243,Z2243⟩,Z3446⟩,⟨⟨Z459,(R (R Z5587 u38 38) u100 100),Z459,Z459⟩,⟨Z1487,(R Z7058 u28 28),Z1487,Z1487⟩,(R Z2449 u107 107),Z3754⟩,⟨⟨Z689,(R Z5990 u28 28),Z689,Z689⟩,⟨(R u65 Z1703 65),Z7191,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2663,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4824 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6807,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z7518,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z5032 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z6897,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,(R Z7765 u28 28),Z2259,Z2259⟩,Z3570⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u27 Z1564 27),Z7082,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2488,Z3860⟩,⟨⟨(R u7 Z714 7),Z6602,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z7220,Z1788,Z1788⟩,Z2825,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4861 u76 76) u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u20 Z977 20),Z6837,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u56 Z2047 56),(R Z7588 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3328⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),Z6928,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7813,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3642⟩,⟨⟨(R Z570 u28 28),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1637,Z7121,Z1637,Z1637⟩,(R u57 Z2522 57),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u71 Z751 71),Z6734,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,Z7268,Z1828,Z1828⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4516 u38 38) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4739 u76 76) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z807 u76 76),Z6756,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1902,Z7404,Z1902,Z1902⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z289,(R (R Z4927 u22 22) u106 106),Z289,Z289⟩,⟨Z1107,Z6863,Z1107,Z1107⟩,⟨Z2151,(R Z7692 u28 28),Z2151,Z2151⟩,Z3415⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z7038,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R Z2422 u63 63),Z3715⟩,⟨⟨Z653,(R Z5797 u107 107),Z653,Z653⟩,⟨(R u1 Z1666 1),Z7155,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2644,Z4068⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z6786,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u118 118),Z7469,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3123⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z6885,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,(R Z7743 u28 28),Z2247,Z2247⟩,Z3470⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5628 u53 53) u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1497 u125 125),Z7064,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2463,Z3760⟩,⟨⟨Z693,Z6030,Z693,Z693⟩,⟨(R Z1734 u38 38),Z7195,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u56 Z2671 56),(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 (R u20 Z922 20) 27),Z6813,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u71 Z2007 71),(R Z7526 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5196 u22 22) u90 90) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z6904,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2264,Z7777,Z2264,Z2264⟩,Z3578⟩,⟨⟨Z547,(R (R (R Z5689 u53 53) u100 100) u117 117),Z547,Z547⟩,⟨(R u127 Z1594 127),Z7091,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2495,Z3864⟩,⟨⟨(R u7 Z722 7),Z6713,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7240,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u127 Z2869 127),(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4866 u76 76) u106 106),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z986 20),(R Z6841 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2071,(R Z7592 u28 28),Z2071,Z2071⟩,Z3353⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z6938,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z7834,Z2334,Z2334⟩,Z3651⟩,⟨⟨Z620,(R (R Z5756 u106 106) u107 107),Z620,Z620⟩,⟨Z1642,(R Z7129 u28 28),Z1642,Z1642⟩,(R u121 Z2547 121),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z774,Z6739,Z774,Z774⟩,⟨Z1832,Z7276,Z1832,Z1832⟩,(R u121 Z2955 121),(R Z4570 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4602 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z782,Z6744,Z782,Z782⟩,⟨Z1837,Z7293,Z1837,Z1837⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4874 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z6846 u28 28),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7605,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3375⟩,⟨⟨(R u71 Z367 71),(R (R Z5342 u90 90) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6961 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2345 u125 125),Z3663⟩,⟨⟨Z632,(R Z5766 u106 106),Z632,Z632⟩,⟨Z1650,(R Z7136 u28 28),Z1650,Z1650⟩,(R Z2607 u118 118),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4746 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z6761,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u117 117),Z7418,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z294,(R (R Z4940 u90 90) u100 100),Z294,Z294⟩,⟨Z1116,Z6870,Z1116,Z1116⟩,⟨Z2198,Z7708,Z2198,Z2198⟩,Z3427⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7045,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2429,Z3727⟩,⟨⟨Z679,(R (R (R Z5824 u50 50) u53 53) u117 117),Z679,Z679⟩,⟨(R u65 Z1689 65),Z7170,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4797 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z6795,Z864,Z864⟩,⟨Z1977,Z7494,Z1977,Z1977⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z318 71),(R Z5016 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z6890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,(R Z7751 u28 28),Z2252,Z2252⟩,Z3517⟩,⟨⟨Z493,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),Z493,Z493⟩,⟨(R u126 Z1536 126),(R Z7072 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2480 u46 46) u64 64),Z3830⟩,⟨⟨Z702,Z6374,Z702,Z702⟩,⟨(R (R Z1759 u100 100) u106 106),Z7202,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4850 u38 38) u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z6825,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),Z7566,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5241 u22 22) u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6915,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),Z7798,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107)⟩,Z3616⟩,⟨⟨Z555,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z555,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7100,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2501,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z739 71),Z6724,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1821,(R Z7252 u28 28),Z1821,Z1821⟩,(R u56 Z2888 56),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4688 u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,Z6748,Z794,Z794⟩,⟨Z1843,Z7300,Z1843,Z1843⟩,Z3018⟩,⟨⟨Z247,(R Z4881 u76 76),Z247,Z247⟩,⟨Z1060,Z6852,Z1060,Z1060⟩,⟨(R u57 Z2089 57),Z7613,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨Z386,(R (R Z5358 u90 90) u100 100),Z386,Z386⟩,⟨(R u27 Z1358 27),(R Z6994 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u126 Z2384 126),Z3689⟩,⟨⟨Z644,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z644,Z644⟩,⟨Z1654,Z7147,Z1654,Z1654⟩,(R Z2612 u118 118),(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4770 u22 22) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),Z6771,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1955,Z7440,Z1955,Z1955⟩,Z3114⟩,⟨⟨Z298,(R (R (R Z4948 u53 53) u90 90) u117 117),Z298,Z298⟩,⟨(R Z1126 u118 118),Z6876,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2212,Z7716,Z2212,Z2212⟩,Z3441⟩,⟨⟨Z452,(R (R (R Z5408 u53 53) u90 90) u117 117),Z452,Z452⟩,⟨Z1481,Z7051,Z1481,Z1481⟩,(R u127 Z2437 127),Z3750⟩,⟨⟨Z683,(R (R Z5864 u53 53) u117 117),Z683,Z683⟩,⟨(R u65 Z1698 65),Z7183,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2660,(R (R Z4216 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4819 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6802,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z7514,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z322 71),(R (R Z5023 u50 50) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z6894,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,(R Z7759 u28 28),Z2256,Z2256⟩,Z3563⟩,⟨⟨(R u27 Z512 27),(R (R (R (R Z5668 u53 53) u100 100) u106 106) u117 117),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1547 u90 90),Z7077,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2485,Z3854⟩,⟨⟨(R u7 Z707 7),(R Z6538 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,Z7216,Z1770,Z1770⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z973 20),Z6832,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2023 71),Z7583,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z6924,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z7809,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,Z3633⟩,⟨⟨Z564,(R (R (R Z5728 u38 38) u53 53) u117 117),Z564,Z564⟩,⟨Z1633,Z7105,Z1633,Z1633⟩,Z2505,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z746 71),Z6731,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z7265,Z1825,Z1825⟩,(R u57 Z2940 57),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4734 u22 22) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z6752,Z804,Z804⟩,⟨(R Z1897 u53 53),(R Z7355 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 (R u27 Z3034 27) 57)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4899 u53 53) u76 76) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1075 u117 117),Z6859,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2126 121),Z7627,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨(R u1 Z398 1),(R (R Z5374 u90 90) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z7018,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2401,Z3707⟩,⟨⟨Z650,(R Z5791 u107 107),Z650,Z650⟩,⟨Z1658,Z7152,Z1658,Z1658⟩,Z2632,(R Z4054 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z6782,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,Z7454,Z1963,Z1963⟩,Z3118⟩,⟨⟨(R u7 Z305 7),(R (R Z4992 u100 100) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z6881,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,(R Z7737 u28 28),Z2244,Z2244⟩,Z3449⟩,⟨⟨Z461,(R (R Z5608 u106 106) u107 107),Z461,Z461⟩,⟨Z1490,Z7060,Z1490,Z1490⟩,Z2454,Z3756⟩,⟨⟨Z690,Z5998,Z690,Z690⟩,⟨(R u65 Z1704 65),(R Z7192 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2664,(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4828 u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z915 u90 90),(R Z6808 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),Z7520,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z327 71),Z5034,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z6898,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2260,Z7769,Z2260,Z2260⟩,Z3572⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5678 u100 100) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1583 127),Z7084,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2489,Z3861⟩,⟨⟨(R u7 Z716 7),Z6610,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z7222,Z1790,Z1790⟩,(R u56 Z2832 56),(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4862 u50 50) u76 76) u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z980 20),Z6838,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2048,(R Z7589 u28 28),Z2048,Z2048⟩,Z3337⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6932,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7823,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R Z572 u28 28),(R (R Z5753 u106 106) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1638,Z7123,Z1638,Z1638⟩,(R u121 Z2535 121),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z758,Z6735,Z758,Z758⟩,⟨Z1829,Z7270,Z1829,Z1829⟩,(R u121 Z2949 121),(R Z4526 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4740 u38 38) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,Z6757,Z808,Z808⟩,⟨Z1908,Z7407,Z1908,Z1908⟩,Z3071⟩,⟨⟨Z290,(R (R Z4928 u22 22) u107 107),Z290,Z290⟩,⟨Z1108,Z6864,Z1108,Z1108⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7693 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3417⟩,⟨⟨(R u65 Z422 65),(R (R Z5380 u90 90) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z7040,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,Z2423,Z3716⟩,⟨⟨Z654,(R Z5800 u107 107),Z654,Z654⟩,⟨(R u1 Z1669 1),Z7156,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2645,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4791 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z6788,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1973 u118 118),Z7472,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z314 7),(R (R Z5012 u106 106) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z6886,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z7744 u28 28),Z2248,Z2248⟩,Z3471⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z5630,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1498 u125 125),Z7066,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2472,Z3762⟩,⟨⟨Z695,Z6138,Z695,Z695⟩,⟨(R (R Z1735 u38 38) u50 50),Z7197,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u56 Z2672 56),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 (R u20 Z926 20) 27),Z6814,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u71 Z2010 71),Z7532,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z6906,Z1182,Z1182⟩,⟨Z2266,Z7778,Z2266,Z2266⟩,Z3589⟩,⟨⟨Z548,(R Z5691 u100 100),Z548,Z548⟩,⟨(R u127 Z1595 127),Z7092,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2497,Z3866⟩,⟨⟨(R u7 Z723 7),Z6714,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7243,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R (R Z2874 u117 117) u120 120),Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4868 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z989 20),(R Z6842 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7593 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3355⟩,⟨⟨(R u71 Z363 71),(R (R Z5301 u22 22) u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6939,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2336,Z7843,Z2336,Z2336⟩,Z3653⟩,⟨⟨Z621,(R (R Z5759 u106 106) u107 107),Z621,Z621⟩,⟨Z1643,(R Z7130 u28 28),Z1643,Z1643⟩,(R u121 Z2548 121),(R (R Z4006 u38 38) u76 76)⟩,⟨⟨Z775,Z6740,Z775,Z775⟩,⟨Z1833,Z7278,Z1833,Z1833⟩,(R u121 Z2956 121),(R Z4590 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27433 ok27433)
