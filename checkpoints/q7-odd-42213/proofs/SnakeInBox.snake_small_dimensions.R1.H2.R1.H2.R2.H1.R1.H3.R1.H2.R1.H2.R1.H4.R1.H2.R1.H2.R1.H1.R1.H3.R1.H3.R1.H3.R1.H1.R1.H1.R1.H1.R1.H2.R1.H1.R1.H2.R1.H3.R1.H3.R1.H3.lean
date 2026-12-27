import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2722930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11745419407) (lf 69825364451415) (lf 3490139)) (node (lf 936845489248256140) (lf 12685107357) (lf 893035) (lf 116557896908816)) (node (lf 1677910025) (lf 7047012421) (lf 2023657) (lf 14228414548)) (node (lf 99517413499013) (lf 14430150867) (lf 3383707) (lf 16913031292))) (node (node (lf 4630683653) (lf 3959873587) (lf 1585320401457250336) (lf 3457381)) (node (lf 15944596496389) (lf 69823216672799) (lf 139104127590605) (lf 13087473688)) (node (lf 981886983952621714) (lf 1794243) (lf 208915598884972) (lf 1376310)) (node (lf 92919941079177) (lf 47834326425623) (lf 3211559) (lf 138552827412566))) (node (node (lf 13355786375) (lf 103366241173652) (lf 130307497435301) (lf 3482023)) (node (lf 117110136316053) (lf 17181425840) (lf 1076488969238724782) (lf 13087506460)) (node (lf 999886538786652302) (lf 1695823) (lf 1720444884831944766) (lf 117659824472116)) (node (lf 1925295) (lf 1843413) (lf 3211577) (lf 139653412798566))) (node (node (lf 9887797121270329483268) (lf 12819341499) (lf 9076870068535266394310) (lf 3359103)) (node (lf 47832447049751) (lf 55531042086981) (lf 2056439) (lf 116558836432926)) (node (lf 417827) (lf 6510223439) (lf 2105597) (lf 1925174)) (node (lf 12684992677) (lf 139103053717661) (lf 3342667) (lf 12684992677)))) (node (node (node (lf 1597573) (lf 8781505959783715618958) (lf 140202833862871) (lf 3408225)) (node (lf 1812111379) (lf 12685058221) (lf 1941739) (lf 126453501706256)) (node (lf 10330320810210796666888) (lf 1477224662940811272) (lf 8523849851) (lf 15033720928)) (node (lf 8412526040113556504708) (lf 1744981) (lf 3375385) (lf 123159530176596))) (node (node (lf 13221568645) (lf 12550824083) (lf 6913040483) (lf 3408231)) (node (lf 46732801155093) (lf 12819226783) (lf 1135037413930401964) (lf 125354526933016)) (node (lf 10478020867438799962132) (lf 7315497029) (lf 1711436586065690684) (lf 14362673238)) (node (lf 792726454291169416) (lf 1540278906820018198) (lf 3244331) (lf 15033262176))) (node (node (lf 13356032135) (lf 4228309015) (lf 1062975421309026468) (lf 3506547)) (node (lf 7822122132367603810436) (lf 680003) (lf 1657385143260479568) (lf 125354795368476)) (node (lf 18144022470681) (lf 7449862223) (lf 9445881521099734106334) (lf 12080472116)) (node (lf 1417261) (lf 12765696389844703002650) (lf 3350935) (lf 17047576702))) (node (node (lf 1171471) (lf 16845889723) (lf 9076870068535266164902) (lf 3473791)) (node (lf 87421443301511) (lf 1630279) (lf 2056403) (lf 126454441230366)) (node (lf 1466531) (lf 5436448785) (lf 3187075) (lf 14228676692)) (node (lf 8707709976289488437388) (lf 9298167940976811278492) (lf 3473749) (lf 8707709976289488437388)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 9371954918371161194702) (lf 3514795)) (node (lf 12013756563) (lf 16980091053) (lf 1941613) (lf 85772107743256)) (node (lf 50029859676187) (lf 12175328519692063703106) (lf 8523833403) (lf 15436374118)) (node (lf 10846928735012479320070) (lf 1531270608053633044) (lf 3522841) (lf 15772319828))) (node (node (lf 13221666949) (lf 4094074901) (lf 1876069) (lf 3539303)) (node (lf 83417800140907063963435012) (lf 140200551768223) (lf 7449927727) (lf 138548666662936)) (node (lf 990895282651873428) (lf 14832771277) (lf 1153060609606910140) (lf 1376363)) (node (lf 1044931881915941000) (lf 14967038151) (lf 3244337) (lf 126459138850916))) (node (node (lf 1677795333) (lf 34638307581975) (lf 61029808365607) (lf 3219847)) (node (lf 30238247673875) (lf 1728707) (lf 1657384043480219696) (lf 138548935098396)) (node (lf 53328528793617) (lf 14027448463) (lf 9445881518900173848766) (lf 548918)) (node (lf 4094009381) (lf 14698569883) (lf 3424585) (lf 4094009381))) (node (node (lf 96217938911367) (lf 1548349) (lf 7047274597) (lf 85771570872336)) (node (lf 118208171532423) (lf 5839052807) (lf 1728691) (lf 139648580960286)) (node (lf 10773132750418740527108) (lf 6510223377) (lf 3293443) (lf 15033983072)) (node (lf 3288719375) (lf 69825498701915) (lf 3408215) (lf 3288719375)))) (node (node (node (lf 1409359877) (lf 11879653521) (lf 193520556818512) (lf 3342691)) (node (lf 15944596496403) (lf 139100905971869) (lf 8389501005) (lf 11275534360)) (node (lf 102815008792731) (lf 1925325) (lf 17114816699) (lf 16912769148)) (node (lf 127005338427527) (lf 14295802005) (lf 3522847) (lf 125358687682646))) (node (node (lf 2617434119) (lf 103915996995733) (lf 13134550210374361710628) (lf 3375473)) (node (lf 117110136283283) (lf 17248526513) (lf 69826438291503) (lf 10940022812)) (node (lf 86441664369572614550765582) (lf 13758931085) (lf 2089087) (lf 12080037940)) (node (lf 1417379) (lf 1761493) (lf 3506485) (lf 139653278580836))) (node (node (lf 92918464454789) (lf 4228358203) (lf 13208364209916567142438) (lf 3441021)) (node (lf 30238247673863) (lf 6778626117) (lf 811091) (lf 11275583518)) (node (lf 53328528744465) (lf 16040845519) (lf 17249067233) (lf 15033172022)) (node (lf 11879686309) (lf 139103322218709) (lf 3195211) (lf 11879686309))) (node (node (lf 44531361882121) (lf 68723570810909) (lf 128108608659625) (lf 11275468816)) (node (lf 13745439023113) (lf 127008023109831) (lf 2023639) (lf 12080930868)) (node (lf 125905692598437) (lf 6107603027) (lf 3449251) (lf 15436636262)) (node (lf 11879702695) (lf 53332690001951) (lf 3539287) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 16040452263) (lf 69825364418639) (lf 3211615)) (node (lf 936845489248256136) (lf 16980091067) (lf 909419) (lf 117657408552976)) (node (lf 2214797333) (lf 4765294601) (lf 2105577) (lf 14362001443)) (node (lf 125906229502117) (lf 14295916691) (lf 3178765) (lf 17046683715))) (node (node (lf 4630814725) (lf 3691405331) (lf 193520556703776) (lf 3506533)) (node (lf 29139004497941) (lf 11732412989545260630046) (lf 139104127590573) (lf 116558433779736)) (node (lf 1286173) (lf 1925339) (lf 1711436586065690684) (lf 1376323)) (node (lf 128104984289445) (lf 52232641372183) (lf 3227943) (lf 139652339056726))) (node (node (lf 10134610055) (lf 99517749035156) (lf 1062977070778040516) (lf 3506545)) (node (lf 99516339626117) (lf 17181409456) (lf 1144045712696787118) (lf 116558702215196)) (node (lf 999903581552459926) (lf 5436465223) (lf 1720444884026638398) (lf 123157382692916)) (node (lf 1532067) (lf 1745049) (lf 3178813) (lf 16912449643))) (node (node (lf 95118293082253) (lf 16845873339) (lf 9076870068535266394278) (lf 3383707)) (node (lf 47832446984199) (lf 125908377247941) (lf 2023651) (lf 117658348077086)) (node (lf 811043) (lf 6510223437) (lf 17249050849) (lf 16912449590)) (node (lf 11611185293) (lf 9298167940976811344076) (lf 3375445) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 1450033) (lf 140202833862815) (lf 3440993)) (node (lf 10134659219) (lf 12685058205) (lf 1958123) (lf 15771762704)) (node (lf 10268876937) (lf 1477237857080344584) (lf 8389615707) (lf 15301640227)) (node (lf 1368103) (lf 186922681647172) (lf 3408153) (lf 125358553464916))) (node (node (lf 10000375941) (lf 837768498751226002) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 46731190509573) (lf 17114325167) (lf 1957999) (lf 126454038577176)) (node (lf 10478020867438799912972) (lf 5167947789) (lf 208915598770236) (lf 15033761888)) (node (lf 1044931881915957412) (lf 1540282755446259734) (lf 3309867) (lf 15772418144))) (node (node (lf 7305658333200028598407) (lf 3691307031) (lf 1062977070777794724) (lf 3252619)) (node (lf 7822230218758660702340) (lf 811075) (lf 1657385143260479536) (lf 126454307012636)) (node (lf 53328528793629) (lf 14027448519) (lf 9445881521099734106302) (lf 15772057652)) (node (lf 3288703013) (lf 14967087323) (lf 3547567) (lf 139654889193596))) (node (node (lf 87420906365063) (lf 12550824091) (lf 9076870067985174806694) (lf 3506559)) (node (lf 118208171548823) (lf 5839118407) (lf 2056371) (lf 10604077086)) (node (lf 1859747) (lf 794705) (lf 3195139) (lf 14362001475)) (node (lf 1433647) (lf 9298167940976408625308) (lf 3490133) (lf 1433647)))) (node (node (node (lf 1597587) (lf 11879702673) (lf 8265145767599913156766) (lf 3539297)) (node (lf 14161240211) (lf 16980091037) (lf 8389501029) (lf 86871619387416)) (node (lf 10404224882845128286226) (lf 1695949) (lf 17114833147) (lf 1925155)) (node (lf 96218610196615) (lf 186922681532436) (lf 3277083) (lf 138552693194836))) (node (node (lf 13221798021) (lf 33538661720085) (lf 59930162520133) (lf 3309933)) (node (lf 86321931657363) (lf 12819341489) (lf 8523735119) (lf 139648178307096)) (node (lf 990895282651873420) (lf 15906513101) (lf 1153060609606779068) (lf 1925288)) (node (lf 483373) (lf 14430036119) (lf 3309873) (lf 15301697636))) (node (node (lf 1677860873) (lf 11437260579116744491030) (lf 13208364209916567371846) (lf 3375485)) (node (lf 47830433718291) (lf 1859779) (lf 1007715) (lf 139648446742556)) (node (lf 18143888220177) (lf 14966972615) (lf 9408965512754617893054) (lf 1597494)) (node (lf 7315234853) (lf 9224371956933029675162) (lf 3457353) (lf 7315234853))) (node (node (lf 113811198828687) (lf 68723570860085) (lf 860263) (lf 86871082516496)) (node (lf 963853893275631750) (lf 6912794631) (lf 1126035161941164210) (lf 1376291)) (node (lf 10773348923200854310916) (lf 123159329751244) (lf 3326211) (lf 15301640259)) (node (lf 7449485359) (lf 53332690034719) (lf 3424599) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 797232803100295312) (lf 1585320401457250336) (lf 3375461)) (node (lf 46730922074131) (lf 1564735) (lf 8389500973) (lf 98966247473176)) (node (lf 120407194837147) (lf 1695939) (lf 9372081034554964132026) (lf 17046683683)) (node (lf 783718705347707014) (lf 990909030104334484) (lf 3178789) (lf 126458199326806))) (node (node (lf 4764917767) (lf 99517816152213) (lf 13134568226422339960868) (lf 3408241)) (node (lf 86321931657349) (lf 12752224432) (lf 110621361574202983892762670) (lf 11275567132)) (node (lf 105014032031895) (lf 15906611405) (lf 69827243663455) (lf 12080144436)) (node (lf 1532077) (lf 1843415) (lf 3522869) (lf 15435915366))) (node (node (lf 92919001325701) (lf 4094124083) (lf 128108608413863) (lf 3473789)) (node (lf 47830433718279) (lf 6778691653) (lf 811059) (lf 98966650126366)) (node (lf 1335331) (lf 16040714383) (lf 2105599) (lf 15301640246)) (node (lf 12685025453) (lf 139103322218701) (lf 3244363) (lf 12685025453))) (node (node (lf 792713258540826760) (lf 68723570745373) (lf 15638257833) (lf 98965710602256)) (node (lf 1677910037) (lf 127008023044231) (lf 17114783959) (lf 442403)) (node (lf 99517145063557) (lf 5704933395) (lf 3482023) (lf 1925187)) (node (lf 12819243183) (lf 69825498701903) (lf 3359067) (lf 12819243183))))) (node (node (node (node (lf 1204357) (lf 16040583343) (lf 69825364418591) (lf 3318163)) (node (lf 936845489248239752) (lf 103916399665309) (lf 876643) (lf 123154966773776)) (node (lf 1677893641) (lf 5436399625) (lf 17181884648) (lf 14362632278)) (node (lf 125906229436549) (lf 14430134419) (lf 3178773) (lf 17047249022))) (node (node (lf 10000343173) (lf 12550840499) (lf 15101305041) (lf 3539301)) (node (lf 46731190542357) (lf 12819325087) (lf 130307497500845) (lf 117657945423896)) (node (lf 33537051025429) (lf 1053962173398220994) (lf 208915598884924) (lf 1597608)) (node (lf 128104447385737) (lf 1540282755446358086) (lf 3309863) (lf 125359358771296))) (node (node (lf 13355835527) (lf 103366241058964) (lf 1062977070778040484) (lf 3359091)) (node (lf 117110136348821) (lf 565315) (lf 7449976913) (lf 117658213859356)) (node (lf 999903581552459918) (lf 7449747535) (lf 14093884496544365527102) (lf 125356405981236)) (node (lf 1925307) (lf 1843353) (lf 3309885) (lf 16913358972))) (node (node (lf 918828891648401540) (lf 12819325107) (lf 8781695141208057757862) (lf 3408255)) (node (lf 87421443301523) (lf 125908377182341) (lf 2023603) (lf 123155906297886)) (node (lf 1351843) (lf 663629) (lf 2105569) (lf 17046683702)) (node (lf 15906218149) (lf 8265136760400524181660) (lf 3391829) (lf 15906218149)))) (node (node (node (lf 1335431) (lf 1369121227842879504) (lf 140202699612375) (lf 3473761)) (node (lf 10403094675) (lf 16980091061) (lf 1925347) (lf 138548129792016)) (node (lf 84122707067016) (lf 1477237857751449608) (lf 8389615675) (lf 15302156388)) (node (lf 56628540203047) (lf 186922681647124) (lf 3473689) (lf 126458065109076))) (node (node (lf 11074117765) (lf 1482805) (lf 15504023779) (lf 3457383)) (node (lf 46732801187861) (lf 17114325151) (lf 8523735143) (lf 10201423896)) (node (lf 846763051944411276) (lf 7315496973) (lf 141304224653501) (lf 15302197348)) (node (lf 1044928033423917192) (lf 14430134471) (lf 3326251) (lf 138553498501216))) (node (node (lf 1122313) (lf 34638307680295) (lf 1892455) (lf 3449251)) (node (lf 1237015) (lf 1614019) (lf 13577299093589848621104) (lf 10469859356)) (node (lf 18144022437905) (lf 14966989007) (lf 9445881521099733975230) (lf 138550545711156)) (node (lf 4094042157) (lf 14832853147) (lf 3375433) (lf 4094042157))) (node (node (lf 96217938927759) (lf 16845856923) (lf 1908841) (lf 3539327)) (node (lf 118207768879239) (lf 6912860231) (lf 1859795) (lf 15771877406)) (node (lf 1351717) (lf 6510223377) (lf 3227907) (lf 14362894422)) (node (lf 3288719399) (lf 1826911) (lf 3539285) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 11879686313) (lf 1843297) (lf 3228003)) (node (lf 7748434236364146507923) (lf 103915996946589) (lf 7315693645) (lf 10200834072)) (node (lf 10404369013426501148690) (lf 1679555) (lf 16980598971) (lf 1335403)) (node (lf 127005338443943) (lf 14295916693) (lf 3293467) (lf 139652204838996))) (node (node (lf 1105927) (lf 11363464594523139899412) (lf 13134568226422340206660) (lf 3285391)) (node (lf 99516071190675) (lf 17248542909) (lf 8523735087) (lf 86871887822876)) (node (lf 990895282651824268) (lf 14832738501) (lf 1139548160517701820) (lf 16912810108)) (node (lf 10994736881380318609442) (lf 122609976533143) (lf 3326257) (lf 15772450916))) (node (node (lf 92918464454791) (lf 3691421721) (lf 13208364209916567371814) (lf 3391869)) (node (lf 30238650343447) (lf 1613893) (lf 1007699) (lf 10603487262)) (node (lf 53328528777241) (lf 16040714439) (lf 17249067261) (lf 14227767350)) (node (lf 7315365933) (lf 139103053766869) (lf 3490121) (lf 7315365933))) (node (node (lf 927837190414786694) (lf 68723570860061) (lf 860261) (lf 9663963152)) (node (lf 1253401) (lf 56630687948871) (lf 2089207) (lf 1376419)) (node (lf 99517413531813) (lf 1728595) (lf 3350935) (lf 15302418532)) (node (lf 7449468967) (lf 53332690001999) (lf 3473751) (lf 7449468967)))) (node (node (node (lf 2483134469) (lf 1466419) (lf 193520556818464) (lf 3391845)) (node (lf 46731190509587) (lf 69823216705591) (lf 68726792429613) (lf 10200989720)) (node (lf 102815008776339) (lf 1794255) (lf 2072701) (lf 17046986878)) (node (lf 1035923583015338118) (lf 1761367) (lf 3227941) (lf 14362173526))) (node (node (lf 4765048839) (lf 103915996881045) (lf 130307766132963) (lf 3441009)) (node (lf 99516339658901) (lf 140750240579760) (lf 140203773452495) (lf 98966515908636)) (node (lf 105014032031887) (lf 14832738445) (lf 1720444884832075870) (lf 13087703092)) (node (lf 1433763) (lf 15101255833) (lf 3506487) (lf 15772467302))) (node (node (lf 92919001391241) (lf 8254890043) (lf 127008828350631) (lf 3506557)) (node (lf 47832447000599) (lf 5704818693) (lf 679987) (lf 10603642910)) (node (lf 303139) (lf 6510223439) (lf 17249067233) (lf 15435874358)) (node (lf 11879686285) (lf 139103322218653) (lf 3260747) (lf 11879686285))) (node (node (lf 936828446616682632) (lf 11658617006051033448476) (lf 15638241449) (lf 9664118800)) (node (lf 18143619768329) (lf 963883583311200390) (lf 16577781975) (lf 1335350)) (node (lf 125906229469349) (lf 6107619411) (lf 3514795) (lf 1597547)) (node (lf 16040468655) (lf 53332689936415) (lf 3391835) (lf 16040468655))))) (node (node (node (node (lf 1335429) (lf 16040452239) (lf 105785658223678075989245982) (lf 3375457)) (node (lf 1543675923) (lf 139100906021045) (lf 1007723) (lf 125353990062096)) (node (lf 2214797321) (lf 1477237857751449668) (lf 2056315) (lf 15033172003)) (node (lf 8412490009117514285188) (lf 8043744303020015894674) (lf 3227925) (lf 117661971955796))) (node (node (lf 11074084997) (lf 12148170899) (lf 1859683) (lf 3359079)) (node (lf 46730922074117) (lf 17114325179) (lf 1067481769849749676) (lf 123155503644696)) (node (lf 33537319477269) (lf 1679437) (lf 1711436586065690684) (lf 14228455508)) (node (lf 128104984289417) (lf 1540282755446358038) (lf 3162411) (lf 126458870415456))) (node (node (lf 13355901063) (lf 4228309031) (lf 1044961022799544484) (lf 3391859)) (node (lf 117110136283269) (lf 581699) (lf 7449944145) (lf 123155772080156)) (node (lf 999903581552427150) (lf 6375989319) (lf 141304358887647) (lf 126455917625396)) (node (lf 1053944579064430754) (lf 123159665344664) (lf 3244351) (lf 17046683755))) (node (node (lf 918828892453707908) (lf 12819325083) (lf 9076843046387410583718) (lf 3441023)) (node (lf 118207768879251) (lf 954875284410613892) (lf 2056419) (lf 125354929586206)) (node (lf 1368227) (lf 6510223437) (lf 3162371) (lf 14227767363)) (node (lf 15906349229) (lf 9298167940976811344028) (lf 3424597) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 11879702697) (lf 140202699579551) (lf 3490145)) (node (lf 14161191059) (lf 12684992669) (lf 2056427) (lf 139647641436176)) (node (lf 1269787) (lf 1477237857751433224) (lf 8523833435) (lf 15435874339)) (node (lf 56628540137479) (lf 1531270608053633044) (lf 3490073) (lf 14227955796))) (node (node (lf 11074183301) (lf 33538661834773) (lf 8634112179769926238370) (lf 3506535)) (node (lf 46732801122309) (lf 140200551866527) (lf 7449927759) (lf 15771828248)) (node (lf 990878240020267148) (lf 14027432133) (lf 1153060609606910172) (lf 15436415078)) (node (lf 1044931881915957384) (lf 14430134423) (lf 3211569) (lf 139653010145376))) (node (node (lf 1677795335) (lf 34638307680279) (lf 57731273482279) (lf 3187075)) (node (lf 17044108140563) (lf 1630403) (lf 1657385142991847472) (lf 15771861020)) (node (lf 53328528793625) (lf 16040730831) (lf 9445881521099197104318) (lf 139650057355316)) (node (lf 7315267629) (lf 14967070875) (lf 3408201) (lf 7315267629))) (node (node (lf 113810124972175) (lf 9224227824150620029082) (lf 7047274597) (lf 83572547584016)) (node (lf 118208171532435) (lf 6912925767) (lf 1859763) (lf 138549069316126)) (node (lf 55528894341157) (lf 663569) (lf 3252619) (lf 15033172035)) (node (lf 4228259887) (lf 53332690034775) (lf 3359063) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 53332689952801) (lf 3309923)) (node (lf 1220629) (lf 139100905971885) (lf 7315693613) (lf 10939990040)) (node (lf 87421711769747) (lf 1794253) (lf 17114816731) (lf 16912449571)) (node (lf 127004935774343) (lf 14832803989) (lf 3522845) (lf 123159664394326))) (node (node (lf 1543577607) (lf 103915996995749) (lf 13134568226422340206628) (lf 3342703)) (node (lf 99516339626131) (lf 17248542897) (lf 69826438291535) (lf 10469269532)) (node (lf 86441664369572614550798358) (lf 15906480325) (lf 1153060608667254972) (lf 17047027838)) (node (lf 1433773) (lf 9076798001593970114710) (lf 3424565) (lf 138553766936676))) (node (node (lf 92919001325703) (lf 20938407988) (lf 13208337187768711561254) (lf 3416479)) (node (lf 47830836387863) (lf 5704884293) (lf 1007667) (lf 10940039198)) (node (lf 53328528777233) (lf 13893165199) (lf 17249067261) (lf 14362001462)) (node (lf 7315234829) (lf 139103053766813) (lf 3162443) (lf 7315234829))) (node (node (lf 1187857) (lf 68723570810925) (lf 15638257893) (lf 10939924496)) (node (lf 18143619768341) (lf 56630687883271) (lf 2023655) (lf 12080021539)) (node (lf 95119098552453) (lf 5839167571) (lf 3416479) (lf 15435874371)) (node (lf 7449600047) (lf 69825498701911) (lf 3490135) (lf 7449600047)))) (node (node (node (lf 2483200005) (lf 3691421747) (lf 1585320401457250336) (lf 3424613)) (node (lf 46732801122323) (lf 69823216672815) (lf 110016824868412175078228012) (lf 10201096216)) (node (lf 981886983818403986) (lf 1925327) (lf 68727732019261) (lf 12080971828)) (node (lf 97318121824421) (lf 52232641470535) (lf 3309861) (lf 15772336214))) (node (node (lf 11208302727) (lf 103366241173668) (lf 130307766132901) (lf 3457393)) (node (lf 99516071190661) (lf 17181425852) (lf 140203773452463) (lf 10469425180)) (node (lf 855771350710796430) (lf 15906480269) (lf 1720444884832075838) (lf 116560312827956)) (node (lf 1532079) (lf 1761433) (lf 3522871) (lf 138553901154406))) (node (node (lf 756688309476966532) (lf 4228341787) (lf 131407143297191) (lf 3539325)) (node (lf 47832446984211) (lf 6778560517) (lf 1666398938913718322) (lf 13087522846)) (node (lf 319523) (lf 663631) (lf 17249050849) (lf 876598)) (node (lf 15906250925) (lf 139103053717709) (lf 3293515) (lf 15906250925))) (node (node (lf 7674638247921714299016) (lf 12685107381) (lf 128108541542568) (lf 13087408144)) (node (lf 2214797335) (lf 5436399685) (lf 2105591) (lf 14227767331)) (node (lf 125905424130181) (lf 5839151123) (lf 3547567) (lf 16912449603)) (node (lf 12819226791) (lf 69825498701855) (lf 3440987) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe923e6c2ef0749 0x9123e7c2f507ea 0x15023e8c0c302f6 0x1f5615087d38a12) (w 0xe2a3ebc377074d 0x17a43ecc52109aa 0x18842bc857b0cb2 0xb6c23a843b0c3e)) (q (w 0xaac0e3457b8926 0x13542a047db854e 0x1f7e32b861c8fbb 0xfe41d547e18c76) (w 0x1f9614582408fc7 0x17343f3c6630bdd 0x1fae1ff87d48fd3 0x18243f6c6570ca9))) (q (q (w 0x10743f8c5210fdf 0x1d610380748fe7 0x14ba3fac4ad0a7d 0xddc1c647f78a26) (w 0x2d405f80148ff3 0x1ff633186608ff7 0x14942a087ff8ca6 0x52400c509080a)) (q (w 0xea2401c0e501d2 0x18ea402c37701c2 0x132429088078fda 0x1f8e06b87e29013) (w 0x1eb23fbc5550fed 0x71a405c5610aca 0x114a406c2a50552 0x155c299480f8852)))) (q (q (q (w 0x198c2f148118a26 0x191426f48138bde 0x15843e546458b02 0x19442ec48158ab6) (w 0x20661468810902f 0x198440dc6630c0d 0xe3a40fc421103b 0x182420f48219026)) (q (w 0x183c21048238aee 0xab42a648258afa 0x19042fa4827881e 0x195c2f248298c5a) (w 0x17ba416c6091057 0x1824211481b9036 0xe92417c5e50aee 0x184430748319036))) (q (q (w 0x208e41185e48c1f 0x14f2419c64d0bcd 0x142429f483589aa 0x20e62898530906f) (w 0x5d40be87b5038d 0x65c025483b82ca 0x20f633186528097 0x90241fc175038d)) (q (w 0x8540e3484189ca 0x13d427c87a29087 0x211e3318638908b 0x18142ef48498c4e) (w 0x212e0da83110b56 0x2e4426c2270481 0x214605c8014909f 0x14ca429c1750489))))) (q (q (q (q (w 0xab41604855851a 0x6d42ba85ac90af 0x216615681468b5b 0x150a42dc515038d) (w 0x7640e3485d895a 0x188432085e890bf 0x218e21c838f10c3 0x17aa432c82f0725)) (q (w 0x155428248678c22 0x5940b381ac90d3 0xa940ef81c690d7 0x198c31342a98552) (w 0x1502437c61b10db 0x16ac0da48718a1e 0x211e42386608b57 0x65c0d748738a7e))) (q (q (w 0x8540ba81b090eb 0x2166205885890ef 0x17bc33087dd074d 0x83c0d748798b02) (w 0x1b5c36f801490f7 0x3ac07680e70dbf 0x1db440186e281cf 0xb0a073c0e70e0a)) (q (w 0x193432c40ed8526 0x214606388509007 0x107a43ec4930a55 0x7e415d487f82ae) (w 0x156c3ca488183fe 0x124c22286a89107 0xcdc25448858922 0xd4c1e78410910f)))) (q (q (q (w 0x17ca444c147027e 0x2236333888b8c9a 0x19342e8488f874a 0xc34449c60b1123) (w 0x152244bc421112b 0x192c2b648998a26 0xa6c0a386929137 0xeac2a087eb019a)) (q (w 0x14241fb85ef0cc2 0x227e3038418913b 0xfdc44e88a18b02 0x794254489d86d6) (w 0x6c2451c443088e 0x229625481df03ca 0x13ca44fc36b113d 0x227434e48a78a36))) (q (q (w 0xd4c28285610d62 0x12416782fd06ae 0x1a9422d84f705d2 0xa5c0e3489d8772) (w 0x226c2ed4287850e 0x106244dc3110002 0x195429247f18fe2 0x1fbc29248a98aee)) (q (w 0x90a456c4231157 0x134c21b483f907e 0x22742ad86b2915f 0x227622d84f70a0a) (w 0x173a458c3f70749 0xc1c459c5e50cae 0x10541ce83c6916b 0x1640d848b7913a)))))) (q (q (q (q (q (w 0x22ee11281c69173 0x1502250c4a10889 0x15d42b948bd903a 0x160c32785d68ae7) (w 0x77c44345758622 0x5f422281b1088e 0x9a413182ba910f 0x541d6822909e6)) (q (w 0x111c0cf817f117f 0x22942528337038e 0x12960248167059e 0x5e40bf88bf038d) (w 0x129422288bf833e 0x1abc0248167059e 0x129423a86a8894b 0x135444285209183))) (q (q (w 0x15dc2f286550716 0x1340d083090b9e 0x1a8c35882e91182 0x1aa445f84469183) (w 0x230445fc2d505b6 0x1abc0248167059e 0xb3c45f48c18d46 0x22fe357804902ce)) (q (w 0x124c0d084a50d51 0xe2c26a8521110a 0x173c2bb85e50caa 0x1ac417488bf060e) (w 0x136421a41a18d46 0x179430e838b094b 0x23040d0461d8aee 0x116c27b819506d6)))) (q (q (q (w 0x68644e86a508ba 0x1062442c3b3028d 0xffc44ec66b0c1e 0xb5422148bf8fd6) (w 0x68434c48c18716 0x14f20d0c8b70ac2 0x199c20c8521098a 0x16042bc86070ca6)) (q (w 0xe9445bc5ef0be6 0x17da461c3f70a12 0x16f62de88c58c22 0x54463c0b71099) (w 0x142429048c98fa2 0x2336056838c9197 0x116c467c4f70a09 0x14920d0c1a111a3))) (q (q (w 0x1fbc21148d38a12 0x107246bc52111ab 0x9543ab48319062 0x236e249875a91b3) (w 0x108a46ec3770749 0x22ac20e48df86d6 0x238e12a875491c3 0x1752472c519038d)) (q (w 0x15fc2c845d58c22 0xb04147880c8b23 0xdc421048e78586 0x23ae16d839291d3) (w 0x1af2476c2db0715 0x20cc32c48ef814a 0xb54290839311e3 0x23ce22284470922))))) (q (q (q (q (w 0x17ac29284d50719 0x16e42bc857d0cb2 0x23ac3ad457d8b6e 0x15bc2b680008b73) (w 0xe4c45983088adb 0xe3440988b08adf 0xb6c3a245eb86ee 0x23de16d875a91eb)) (q (w 0x1cb247cc3290a41 0xdb433d48fb85b6 0x23fe13484f291fb 0x522dfc57f0b7d) (w 0x9043e88901844e 0x24160ca81c69207 0x1cb2483c4930e89 0x46409949098926))) (q (q (w 0x220435f86dd038e 0x8d40aa814f04e2 0xcfc1b584dd0846 0x2a4451838d0676) (w 0x5b424481670e72 0xcfe221844703ca 0x1af41008119038d 0x59c0aa81470286)) (q (w 0x242e0b3880d11be 0xcfc3f582550db6 0x198430485b70bce 0x19642c085770af2) (w 0x79429086530caa 0x110c22384890922 0xb9a19fc5090a3a 0x11140d8833700b2)))) (q (q (q (w 0x66c33d821502f2 0x242c21181b702b2 0x16de1b5874b02ce 0x17441c981050611) (w 0x182c2bb85790bca 0x22fc36d85b70c12 0x12417482cf06d6 0x16de19f82d50712)) (q (w 0x16da2bfc57f0b75 0x86404245b784aa 0xcbc19c867d0e42 0x15bc1738159009a) (w 0x23cc1b5803310ca 0xb542db87390152 0xb3c1d883b3067e 0xcbe1c4850905d2))) (q (q (w 0x236c2bc86590a41 0x95419fc5b90bce 0xc1a2dbc5090152 0x11d41b585770b9e) (w 0x241c47a85210caa 0xba419785b70e8a 0x684284845d08b6 0xa419b82e6865f)) (q (w 0x5f44438445088e 0x146c0df819a8b6f 0xe14113831709e6 0x1114019801505ce) (w 0x1240b382cf0886 0x146c18b88a28b73 0x14740b3819b037e 0xe1411384f30a72))))))) (q (q (q (q (q (q (w 0x13dc2238185002a 0x6dc25445bb82ce 0x16dc2dd83370336 0x1240b382cf0912) (w 0x14741c4845d08b6 0xc642dc45bb865e 0x1114019817d05ce 0x14e419785bb0886)) (q (w 0x117422d84f7059e 0x108a2ddc51d0712 0x156c2dc46619126 0xcc0be82e70632) (w 0x16e61678443088a 0x16dc483c55b0e6d 0x147416785b90912 0x242e12a87648b73))) (q (q (w 0x16ec2dc855b0e9e 0x68422e845b09ee 0xe4a2dcc8d10712 0x11d41b582db116a) (w 0xdac18345bb8f72 0x16ee2ad85ba921b 0xba411680a9065e 0x243e2dc88d10342)) (q (w 0xe322d4c5a90369 0x244e290891191e2 0x16ea48ac4d30869 0x242429045bb85d2) (w 0x245e2f385790cb2 0xe4a2edc5db0621 0x23ee284891711f6 0xaea48bc28b1191)))) (q (q (q (w 0x8fc41d819f054a 0x21dc0e3419f844e 0x8fc1228225004a 0x9c40cf801502f6) (w 0x18242bb86550a4a 0x1b9c36481550846 0xb6c3da836b117e 0x67e0b389170a12)) (q (w 0x1b2248cc27f038d 0xdac249886502aa 0x179c2bc86590a42 0xcfc48b819f0726) (w 0x142419788fb032a 0x1240b382cf0b76 0x16e446881a108b6 0x14843f685ce833f))) (q (q (w 0xdac24982db060e 0x1b9a19fc6c908ea 0x15ec1b5875b117e 0x66c10081ff110a) (w 0xa2c48b824502da 0xba416783b1067e 0xcfe284804902ce 0xa1614a8285038d)) (q (w 0xcfc19742959206 0x67c05280970b72 0x5ec480432f8342 0x20fa19fc2450482) (w 0x98e24784eb04c6 0xb3c2ad89170da5 0x66a2dcc04902ce 0x179e02485bb82ce))))) (q (q (q (q (w 0x19541c584d50a49 0x18fa2bbc5770bca 0x1956306863f8c82 0xc1a41fc42309a2) (w 0x11d447dc4231126 0x241a480c36b05b6 0x1d3a2dcc0a50b72 0x67c19785b90ab6)) (q (w 0x67e0d088d1121e 0xcbe16d8475060d 0x17a2dcc7df0b9d 0x15842824903804e) (w 0x174e32085d2920f 0x2a4477490f8b1a 0x246048822a91df 0x241a48dc0530cf1))) (q (q (w 0x247e22d891d89ee 0x162a490c4a30889 0x159c000458b9056 0x9543b145678ad2) (w 0x1edc0aa89008ad3 0x1cd448b85b70da2 0xb3c3b182550e9a 0x116c024816705d2)) (q (w 0x247c3e2838908ba 0x66a0cfc1a1033e 0x55420e49179102 0x239624788e49247) (w 0x66a492c58b0719 0xf1a14ac167052a 0x67c1c48927882a 0x16042f783a8833f)))) (q (q (q (w 0x152a494c38d0bc6 0xddc458492b8a26 0x24be06b86dc925b 0x89c1cd80290029) (w 0x76c12181b109e2 0x24c6428833f02ea 0x13cc0bd83830029 0x24c445d88510486)) (q (w 0xc7418f829507d2 0x98c1dc82fd0626 0x116c27b8195067e 0x59c024885108ba) (w 0x24242914263859e 0x17bc0c285810ca6 0x1cdc45880150a12 0x13cc2a983750706))) (q (q (w 0x146a1c1c2e9059e 0x214412183830ab6 0x9c43998735059e 0x1fac0a386d88707) (w 0xeac2f985790cce 0x154c079873707ee 0xba41c184eb044e 0xd4c1ab831d0e6a)) (q (w 0x1c8406e82cf05fa 0x181c20e40f38e52 0x19e42f781590b02 0xb41fb807f0756) (w 0x240c2a980150e6e 0x90412284eb044e 0x7e439080dd01e6 0xd4c2f381bf03fe)))))) (q (q (q (q (q (w 0x1ca417e83570696 0x117c27b82e90772 0x12442881a108ba 0x98c46882cf02ce) (w 0x111a079c91f082a 0xa14464426385ca 0x235a172c167032a 0x1e2c361849302aa)) (q (w 0x1e4c3c885b705ca 0x124167872706d6 0x220c28481a108ba 0x247c3c988d108b6) (w 0x682079c19f01e6 0x67c079873f11c6 0x19f410c8082833f 0xc2402680530e42))) (q (q (w 0xd2c45182d506d6 0x1d84174831306ae 0x18c04040838b9a 0xeac40d842085cb) (w 0x1cda1c1c3f70697 0x1d1222fc72907ee 0xc3416a84751146 0x41c33185cd0612)) (q (w 0xc7c1d583830bde 0xe0e1b583f70626 0x1d3c1c180dd0e71 0x116c17487410ab6) (w 0x3cc48f81a108ba 0x228c3ad40f385f2 0xc2418682d508ea 0x1084305864d0ba2)))) (q (q (q (w 0xba408080ff06d6 0xc4c18f845d08b6 0x11d4083830c81ff 0x20c1b5875b0842) (w 0x198c30385cd05d2 0xba407f83ab0bde 0x1d92041c45d08b6 0xbe43ab808307ee)) (q (w 0x68407982550ab6 0x116c27b8505123e 0xb3c1dc82fc8107 0x20e024819f0106) (w 0x24b4079c8a10bdd 0xdac3c9881507ee 0x67e049838681ff 0x3fa0d0c36b0695))) (q (q (w 0x1e841e1850505d2 0x116c27b83bf123e 0x2b42f540ff8106 0xe0e1df808285f3) (w 0xe3222dc04d0619 0x52c4704553812e 0x124c290457984f2 0x146c0cf84f28b03)) (q (w 0x22240a082670122 0xc741ab819f859e 0xefc3cf826785fa 0x105402482cf02ce) (w 0x16de1c4822d0a3a 0xfdc2db83bf0dc5 0x20c22e84f707da 0xd4c17e45eb81fe))))) (q (q (q (q (w 0xefc37185b70be7 0x24b22dbc049059e 0x16dc3f5c509116e 0x117417484f70bd6) (w 0x99a2dbc0ff0106 0xf0c3c886e1077e 0x105402482cf02ce 0xefc17e4267845a)) (q (w 0x99c1a98049059e 0x1474041845d09ee 0x20a133c5b701fe 0x8ac45345b78786) (w 0x17ae1b584188457 0x21462f78663113d 0x3ac3c383f70756 0x228606682e90dc2))) (q (q (w 0x9b6136826b09e5 0x9b40a2826511fd 0x8ae07283870456 0x1b8a453c3f70fd5) (w 0xc741ab88a70456 0x16dc45083bf05fa 0xb3c17484f702ce 0x1474041845d0092)) (q (w 0x16de133822d01fe 0x12416783b50be5 0x1bb407582fc876b 0x99c1da85b7063e) (w 0x99e0418049059e 0xed63ab87eb0ea9 0xed42dbc36b117d 0x3fc04182e90786)))) (q (q (q (w 0x148a133c26707fe 0x99a13bc49b04ee 0x67a133c083077e 0x20120cfc2cf0456) (w 0x1bc2115c3f901e6 0x1d941b5822b033e 0x147420a82e902ce 0x1e8c3ca87c9045a)) (q (w 0xbf418e835306ae 0x13dc13383c3077e 0x20c22e8049059e 0x205c301419f81fe) (w 0x502115c4070622 0x16f41d44267822e 0x156c0cf43b584a6 0x198c2f788dc833f))) (q (q (w 0x514072811e880f 0x230c3a745bd828e 0x1d0439f83770ab6 0xe0c0cf80ff05d2) (w 0x227a0cfc0830786 0xcfc0cd4407880e 0xb3c0b381ff056a 0x220414a419b8092)) (q (w 0xe1c136811f0516 0x66c0a2814701ca 0xfdc1fc86f10337 0x1fec1e182e9080e) (w 0xd4c18e831f02ce 0x12416782fd06ae 0x22fc0cd86e2852b 0x1240b387fb0eae)))))))) (q (q (q (q (q (q (q (w 0xa2448c419b859e 0x1e8c1b5819a880f 0xc7c1e1845d052a 0xbf41ab8353063a) (w 0xb3c04184f7033e 0x156c07f80490706 0x1fec19f89168337 0xa56167804902ce)) (q (w 0x1d5445f85bd0dc1 0xa54145827f056a 0x3fc0cd888306d6 0xd5c1a9831d0786) (w 0xb3c041819f05fa 0x1fc2041c0490706 0xfdc1b584930a12 0x1e1c3c5879501ff))) (q (q (w 0x20e04188d08337 0x67e29e88470995 0x111214ac2550eb1 0xd4e223833f866e) (w 0x234404185650f5d 0x14ac478838a86af 0x23442ad83568707 0x1176331861a86af)) (q (w 0x2b43fc88f10a49 0x3841da45bd84f2 0x76416145f38542 0x180e120802f030e) (w 0x15123f5c8730995 0x114a3fdc45309a6 0x21ce1d4881789b2 0xb0415f8213080d)))) (q (q (q (w 0x228605286be913f 0x1f6a453c0a50ff1 0x22de15f82c3042e 0x13ac45dc1d9047d) (w 0x2032461c1df0a62 0x8fc15f86030306 0x23261b7830c8c07 0x14f2468c0970211)) (q (w 0x211c26748ff895a 0x162e2c581089207 0x151248bc64d0ccd 0x119a48cc7d7111a) (w 0x247e27b8477085a 0xe3c498c8b3061d 0x2942c5838e9267 0x200c30f458b8292))) (q (q (w 0xb0c0ec82449007 0x24d6409838c83b3 0x1f1420349378fae 0xa3c0e34939851a) (w 0x1644084493b8502 0x24964928108927b 0x1154291883d0c4d 0x1492313c4290926)) (q (w 0x2446284883d9222 0x24fe22c88290751 0x8fa4a0c0a51221 0x6ee0dd8225030e) (w 0x243e186890f0211 0x9124a1c6570c51 0xd54261494582da 0x25262dc830a928f))))) (q (q (q (q (w 0x252e25b84b91095 0xc2a4a6c4d908ad 0x193431e494f8fd2 0x1424256862692a3) (w 0xddc17789288c4f 0x254e20287d49253 0x115a437c86f086d 0x17dc26d86110c5e)) (q (w 0x17de269845289b7 0xed61d484db0769 0x136e40682890c05 0x187a301c8f10a51) (w 0x1844311461f8c9a 0x255e430843492ab 0x18aa4acc4910a61 0x19043164917922e))) (q (q (w 0x17964a185e48c5b 0x11aa4a1c4930a45 0x1904310495b85d2 0x17464a885d08c43) (w 0x2034320c1f90581 0x20324a8c289080e 0x257615f82c3042e 0x2034109806d0411)) (q (w 0x2574144840712a2 0x101c10b82c28413 0x254644f82ab0fb6 0x257e29984eb0481) (w 0x5b427589590875 0xb0a4acc2450482 0x25341d4496183be 0xf641ee80c8929b)))) (q (q (q (w 0xc00585630a66 0x258e08c826e8017 0x10e24b2c88d0fad 0x9c122496785aa) (w 0x12b43c64025804a 0x1e341bb879a92d3 0x10e422e85ee92d7 0x10a417782db0752)) (q (w 0x17be0fd885e88bb 0x384202896512a5 0x2596020846690bf 0x17ba0ecc28903b1) (w 0xb0c1208245044a 0x148440384d092db 0x25c6277823e92df 0x6044064973888a))) (q (q (w 0x25d61b7830e8303 0x152a4bbc4ef0485 0xa84400497983fa 0x15ce2b980009003) (w 0xafa4b7c50912dd 0x25f6138897b8536 0x12b426785d10619 0x10a422a45d186de)) (q (w 0x2516138894492ff 0x2606177842908ad 0x260e24885070a61 0x24fa446c88d074d) (w 0x163a49fc4ad05de 0xddc4a0495592aa 0x261e40682c0930b 0x19ba315c64d0c55)))))) (q (q (q (q (q (w 0x7f4472464d86de 0xa4414181c69313 0x262c0fe892a9317 0x24de1bb8936931b) (w 0x14c22ccc5cb0b31 0x9044b684eb0912 0x15424b6c28d057e 0x1d722a7c54f09c2)) (q (w 0x14ca2a8c6e901c2 0x1eda4c7c8c310b6 0x10143e9499185b6 0xb40f181869327) (w 0x1d61ad8074830f 0x146a0c3c165030d 0x122c26041e3891e 0x10be169842e8983))) (q (q (w 0xe1a17ec2cf05f9 0xb34173438785a2 0x6760b3819c85cf 0x129a261c48b0985) (w 0x122425444a78912 0x6260b281888953 0x17ba048c26b0121 0x122c4a3426b82ca)) (q (w 0x17be05e87e48a37 0x64224fc481093d 0x5740b8419182be 0x12ee24184ba82e3) (w 0x5ca215c4850855 0x11c44c0417382ba 0xa5e14b88c28fcb 0x6ea452c4891149)))) (q (q (q (w 0x15744a841bb8386 0x189e23786269187 0x24fa4a3c2b91319 0x120c4a5493f88e6) (w 0x174623985d09297 0x22b8c5710001 0x169c0da40018ad6 0x15ae2eb8310836b)) (q (w 0xc422d3c5d90621 0x177c18845d78bba 0xc462f083108bb3 0xf222eec5fb0791) (w 0x18041e445df8bfa 0xf262ff83c88bc3 0x10aa2fdc6150855 0x185c21545fd8c32))) (q (q (w 0x17fe32384de8857 0x177226fc64909bd 0x195c2ef45dd8cc6 0x17fe32b85fe8bbf) (w 0x17822c7c6110b1d 0x172c2cb45e18c22 0x6d632781b48b2f 0x22b5c64f0ad5)) (q (w 0x19442d340018ca2 0x161e32585868b4f 0x168a2cec64b0b39 0x192c2fd45a38c96) (w 0x175e31a85d68b97 0x15c22cac6050b29 0x18142ec45718c0a 0x16d62e485b48bb3))))) (q (q (q (q (w 0x5218dc31b0029 0xb3400a42d185a2 0x17263be8014859b 0x52167c2cf0029) (w 0xc5400a42d385a6 0xc861908014862b 0x522fdc7250029 0x1da400a46018eea)) (q (w 0x18463c080148c0b 0x5230ac7850029 0x1d4c00a46178eda 0x18d63bc80148c33) (w 0x52323c6a10029 0x1cf400a46498ee2 0x193e33f80148c97 0xc9200ac6c10029))) (q (q (w 0x2419240138026 0x3e00783248013 0x242192c16b085d 0x1c542e4409182d2) (w 0xb4e0b582d2885f 0x10aa2e4c1630bf9 0x58c2e5442b82c6 0x17ee37a85fa8b97)) (q (w 0x18122fec70d0c01 0x1c6430846018e02 0x184638e86148c0b 0x186230ac7050c2d) (w 0x1c4431a46178dfa 0x18d634b86468c33 0x192a323c7090c91 0x19dc32746498df2)))) (q (q (q (w 0x5635c80148c97 0x221a327c2b3128d 0x11c422e465188fa 0x5f4113824288bb) (w 0x198e17787468caf 0xeac1bf82f10ad9 0x12b43a34677874e 0x1a8616d87b88cff)) (q (w 0x153c0edc1db1311 0xb04360c2bf0a9a 0x1c9627d840f055a 0x262c32782ab0581) (w 0x1cf6017823e8c9f 0x7ec0e381bb044a 0x25b416182bf052e 0x9140c381348377))) (q (q (w 0x1d4e2698520826b 0x1da63ef87ed086e 0x1db61bd83791135 0xc3a3b8c0a50725) (w 0x294432477586d6 0x1986330830e8ef3 0x1364122816d0871 0x1df61c9838b012e)) (q (w 0x1df23c0c1e5094d 0x1e023bec82b0fbe 0x14cc11f87818676 0x1e1627084e50a62) (w 0x14dc29981df10b5 0x221e289854c90b7 0x71a0ddc28d0375 0x15b244dc2170426))))))) (q (q (q (q (q (q (w 0xfc443840d181a2 0xd841b3831090e3 0x25461128962928f 0x260625583ed0a91) (w 0x89c1c280ef0129 0x127a04ac0b7022e 0x107208bc5d90c66 0x13ec443449f903a)) (q (w 0x1d9415686dc8c67 0x263619d84a69313 0x155c20782ad0c65 0xa841ff8542932b) (w 0x266619d8532932f 0x10a44cdc4ad08a5 0x267e16d830e933b 0x1c2a1b3c3670845))) (q (q (w 0x26860ae8163086e 0x10d2068c0d901a1 0x1dcc3bf89a38926 0x250a4d2c2c50596) (w 0x170c13e49a78a12 0x15b22e1c25d036a 0x121c2e149a98136 0x14822e1c52b0a42)) (q (w 0x96429f49ab890e 0x8ae2ec822b0b56 0x9d44d6c50d0a49 0x26c61b5883e935f) (w 0x26ce0f781f30a7d 0x26d616482c50715 0x10da4dbc5571071 0x12044d549b9890a)))) (q (q (q (w 0x26ee01d84569357 0x26f60f981ed12fd 0x26fe146828b0da1 0x10d201cc0391375) (w 0x120c29e49bb8852 0x7c409c49c1890e 0x12044dc41f183de 0x12740e685229373)) (q (w 0x245648a8522893b 0x12724e1c36d061d 0x3c2fe449d915e 0x1812457c0090026) (w 0x1c6449c49c5818e 0x144429f4939851a 0x240078614938f 0xc3a4e4c79f0026))) (q (q (w 0x272e21088939126 0x108a4e6c27111a5 0x72c24e4895912a 0x1fb43ef849d839e) (w 0x274616f830a939f 0x14844e9c8030869 0x275e14f85aa93ab 0x238224fc49f0fa5)) (q (w 0xfc42ec49d98a12 0xfc42ed49db87f6 0x103c37049dd87f6 0x124c26849df8f2a) (w 0x227c102840693c3 0x1f22104c95d0412 0x8fa4f1c48f0a92 0x278a4f2c16902ca))))) (q (q (q (q (w 0x13ac12149e38916 0x1f6c25f854e93cf 0x71a4f4c289080e 0xaf425f84eb1176) (w 0x27a64f4854f0a9a 0x1872449c8930831 0xa2c122461d8926 0x27b63ef843493d7)) (q (w 0x1e4437082090d01 0x82434349ef8e02 0x142c29049f18f6a 0x118410185ba93e7) (w 0x20b41c945bb88ce 0xc96246832493eb 0x27de20e882d0719 0x14fa39ec73d0481))) (q (q (w 0x81426049f98ffa 0x18ce319889913f7 0x14f24ccc999136d 0x1b8a4fec41d103a) (w 0xd3c26149ff81aa 0x270e02989c2869f 0xe2a500c0a50719 0x114a501c62310ce)) (q (w 0xc1a1a1c3450686 0x5c21a2c2c7058a 0xd5c23141d383a6 0x13d429c846106af) (w 0x214642887d6940b 0xf9e1f5831707cd 0x1fca1f5c2ef0751 0xa341204a0782aa)))) (q (q (q (w 0xe9c26a88fe9413 0x283605e82409417 0x283e25685091011 0x67e2568509033d) (w 0x1fae24985090fd5 0xb0c0fd82970435 0x7643ed4a11851a 0x217c39b4a138aba)) (q (w 0x285e2b1896c942b 0x2866255846d0995 0x150a50dc38709e5 0x11243964a1d8cd6) (w 0x133a50fc4910926 0x13542944a218c7e 0x1884433865b0722 0x10d21c8c4350c46))) (q (q (w 0xbbc2e845298ea6 0x17d42e988c88ba3 0x25923a9c2ef0752 0x92c22b4965807e) (w 0x21b41d283ab09b2 0x1f9c1d34a238fce 0x289e20c8a258c0e 0x1cd2512ca250839)) (q (w 0xcdc25348d391a6 0x142445486649453 0x155c4954a2b8fa6 0x117c1bb8a24945b) (w 0x1f9c3eb4a2f8e52 0xe9c12485409463 0xe32124c7e70ffa 0x194c2f185250462)))))) (q (q (q (q (q (w 0x28ce1bb85090492 0xa4c15f82a90a61 0xdb420c42a991ce 0xbbc1a54a358cf2) (w 0x114a51bc36b07f2 0x28ee2578a3985da 0x28f626786550845 0x1f5a51fc3710845)) (q (w 0xa344694a4181c2 0x2d442648d384e2 0x28262728a08909b 0xbbc3e6898108a5) (w 0x291646a852a9487 0x176a523c157147d 0x232c39b4a498cee 0x1414221855b0922))) (q (q (w 0x1cbc3968477085a 0xe2c3e682d505b6 0x181c41587ed0fce 0x232e1bb84190c12) (w 0x13d42ad86c110ad 0x1ca41fc86d9055a 0xfb41e2872b0dea 0xefc22f46c1877e)) (q (w 0x1b061e2872b0d82 0xd3400280670101 0xf3c208811f0626 0x20340368147027e) (w 0x194c46940058426 0x1ca439383770492 0x1b0439083bf0786 0x20614687350a12)))) (q (q (q (w 0x227c33c836d1195 0xf0c2ad87290e4e 0x1bd439983bf09ea 0x1cd404087370fb6) (w 0x1bd4399828d0512 0x20636083c50e56 0x232a08fc0e1126d 0xd3627a821386d6)) (q (w 0x156c1a6864f0e69 0xd3637a873309ea 0x1433c836d10fd 0x33407086090db2) (w 0x2b446689371056 0x262c14182930d76 0x1cdc51987350522 0x1ca43938377069a))) (q (q (w 0x20438f83bf0786 0xf1439586f50e66 0x1c9a002c6c10e42 0xf0c27a87291196) (w 0xab415f4081877e 0x1c9c42880e10db2 0x156c1df83c30e52 0x19e40a886d8869b)) (q (w 0x1ccc15f88b7055a 0x1b041a643cf8dea 0x141e2872b0e42 0x181c1048a34869b) (w 0x142442f82490db2 0xf1439586f50e66 0xd3439b86c10e42 0x1ca41e1872706ee))))) (q (q (q (q (w 0x52c5174249877e 0x1b6405e80e10d76 0x1bd4399895d12da 0x284415f44118e52) (w 0x92439a84110c9f 0x1c841df83c30e4e 0xf143958005069a 0x1ca410987268493)) (q (w 0x1cd41df83c309fe 0xf1439582490ac2 0xdac04042138d82 0xf143958a330e6e) (w 0x1c9c1df87290d82 0x1c84109871f0786 0x141c44e85408103 0x77c4db85310e6e))) (q (q (w 0x1ccc2b086f5038e 0x1b640708a268427 0xa6c0fd8213054a 0x15841b582bf0586) (w 0x1c9c1bb80810e6a 0x141df83c30e52 0xf1439587210d82 0x11840418462800b)) (q (w 0x12b44628a1c8103 0x10b422142138f9a 0xd36248824988ee 0x104606380b90bf5) (w 0x7f40ef889b0435 0x1bd43998a2d057a 0x1f6c25181ba8437 0x1bd439982250436)))) (q (q (q (w 0xb6c3b841bb851a 0x1b0617783aa8437 0x1c7c3b8c2550e41 0x13d42ad850490ff) (w 0x1443f86989197 0x124c1b584d09423 0x170a50ec2bd0416 0x124c1b584d103e2)) (q (w 0x1f6c36c81c901aa 0x18fc3908a1d055a 0x182430685990fda 0xa2c1e7841d0c26) (w 0x232c2368a11045a 0x1bd437987330ab6 0x72609180050d32 0xe340f8c3b90e4d))) (q (q (w 0x4dc1d381250e52 0xab439086d901aa 0x4de00286990536 0x13d42828a190a95) (w 0x135409b82bd0416 0x124c290852b0a0e 0x1fb441586130b32 0x18fc30387e70c12)) (q (w 0x1aec0aa841d0c1a 0x4de00286990392 0x1fb409b827110f9 0x55420e855b0c12) (w 0x1434c81c90d76 0x143b88698826f 0x35420786d88393 0x42417787210e52))))))))) (q (q (q (q (q (q (q (q (w 0x25c33c8053112e 0x13ac28c82411136 0x133c255854b0a9e 0x1bd439982bd0416) (w 0x16441b580050d32 0x170e306863f0c26 0x152c42584ab1471 0x141c269850b0a1a)) (q (w 0x14940f5849b0932 0x170c13884070a56 0x1cc439186f30e66 0x11dc397846d0dea) (w 0x181c43686090fda 0x156c282836b0832 0x1c7c27a81370e5a 0x22dc33c45c38392))) (q (q (w 0x91404b810900a6 0x101c36c818301aa 0xaac15687db0e42 0x1a6437a87330b86) (w 0x10643098591000a 0x4dc396855b06d6 0x239a09bc1c90e3e 0x1aec0e4c2811136)) (q (w 0x5541e786d90cf2 0x1bd4399814f02b2 0x225a1e7c0050d32 0xf3c09b45c38202) (w 0xf8440841378ab6 0xa3443f47718526 0x132a43ec0050d32 0x28b415e84ab0416)))) (q (q (q (w 0x6ec11f4a118aae 0x1c840f282550e3e 0x1bd43998a110fb6 0x11b42ab80050d32) (w 0x1074306863f0922 0x13d4282887d136e 0x4dc39a8557079e 0x6ee45e841c826f)) (q (w 0x13dc23b842d0101 0x2846256872f10fb 0x27f424984ab0e5a 0x4dc39b85090fe6) (w 0x28660c189088fe7 0x1ca439080dd074d 0x91c3904a1d89f2 0x2874282846d08aa))) (q (q (w 0x150c29e84d309aa 0x15840028699095a 0x13dc23b8504943b 0x158450e872f144f) (w 0x1cbc06e8a0a943b 0x13e427b87290e42 0x1ff43f380050d32 0x28be06e87209417)) (q (w 0xb6c1c981051125 0xbac1be8a48946b 0x225451282df05b2 0x1f9c08280fb061e) (w 0x107430588910c0e 0x7dc12f82a281f7 0x143c43885dd13fa 0xe842b685c70bb6))))) (q (q (q (q (w 0x35c06980db05d6 0x1644084889501ba 0x107430387fd0c26 0x40418183aa81b7) (w 0x1f9c16f82d901b6 0x36e07d841d0c0e 0xdf421a84950bb5 0xbac512867709b2)) (q (w 0x224c183810100a2 0x1c9c1dc872901b6 0x1414236836b146a 0x158450e872d1416) (w 0x1ff444887f30e6a 0x20ac3ef87e710da 0x107430486070c16 0x1a6439887230de6))) (q (q (w 0x36e09b8737000a 0x114a07dc4b30a79 0xa8e1d5825f9052 0xb0a181c4ab1421) (w 0x4041d543a19136 0x171e2ea88c5061a 0x13222eec31307c9 0x1fce25688ff108e)) (q (w 0x2424423c36b0fe1 0x1cdc2b087350a12 0x1ff429e4871826e 0x142444e853c9127) (w 0x21c418185610e6a 0x4de1b581370e6e 0x4dc0e4c1c912b9 0x56433c81550d76)))) (q (q (q (w 0x1a6406d814f0db2 0x36e39986f5000a 0xafc2a781fd1275 0x221a09bc8e7055a) (w 0xb6c431487189ea 0x55417489009417 0x2dc04786bb076e 0x60c2fd872d0116)) (q (w 0xfb4144823f0e7a 0x1c9c06d845f09f2 0x23e00286990822 0x22e045808d0285) (w 0x45403c81b300c1 0x3642c185930212 0xdec3b6856b0bae 0xe4c1c684230656))) (q (q (w 0x20cc307812b0252 0x196432e85910b2e 0x55428485250cbe 0x9c414686bb0e6a) (w 0x17ec00b873d0186 0x1ccc047880d0116 0x1bd439887230de6 0x1c841fd83f107da)) (q (w 0x36c39b83ff0db2 0x1a642088727012e 0x14c0844079800a 0xaea045c9dd01a2) (w 0x287c46b408d9136 0x158439a850906e2 0x3462c8808a811f 0x26c430986610652)))))) (q (q (q (q (q (w 0x82c46f836d00a6 0x23c28282bd08da 0x1ccc406808d0cf2 0x1bd439887230de6) (w 0x36c1ff86d909f2 0x34206cc0050d32 0x108c330861305ae 0x1414236836d00a6)) (q (w 0x1cc439186f3011e 0x1434c84f901b6 0xf9c1e98008811f 0x7a409e806f0666) (w 0x23403d80850ac2 0x23c33c8209042e 0xac35d815501b2 0x9400b80c30062))) (q (q (w 0x89c11c823b0bf6 0x13ac27784f1044a 0x25c208872700f2 0x1434c86f50e66) (w 0x1b6439083ed082a 0x36c22f873707fe 0x165c0878128804b 0x1b432f80a5028a)) (q (w 0x101c15a88d30d76 0x1bd439982710516 0x9140c0808c8057 0xee4015872680df) (w 0x1bc14586bb02aa 0x1a6411282270bf6 0x9422f83ed000a 0x1b6439986f50412)))) (q (q (q (w 0xae06d873707fe 0x17ec013802d00f5 0xae4036814701de 0x9041218407056a) (w 0x1bd439982090056 0xffc36c845f07da 0xae01280db0e6e 0xc0c425829d0a7d)) (q (w 0x149c396849b0932 0x181c3f687fd1286 0x101c0f584230c12 0x1c8c379873304e2) (w 0xfec1f886f50e62 0x1be28480db0e42 0x17ec0c2890911ad 0x1bc1208245044e))) (q (q (w 0x158439a850906e2 0x19e40ac80250e6e 0x9600286990056 0x1cbc037c2f30ad9) (w 0x277404584770136 0xb6c16b85910e5a 0x2254330861305ba 0x1c9c1b680530846)) (q (w 0x9428283b908da 0x1c84015867902b2 0x1bcc39b845f09f2 0x1434c87310e46) (w 0x280435d402581b6 0x1a6437a8733026e 0x156c06d83ed000a 0x26c06781088057))))) (q (q (q (q (w 0x1b641f985db0ada 0xd1c179876d0056 0x270c44a82dd05ae 0x1cc439186f300a6) (w 0xf3c06d80050d32 0x1db41c6402b8ab6 0x1bcc0848051009e 0x225203cc7310e46)) (q (w 0x414053809b00de 0x170412b80d500f2 0x1c8c37985a70bb6 0xf3c00286990e62) (w 0x1be06d83fd07e6 0xb5c1c981050cc1 0x19e410486d900de 0x8b437a87330056))) (q (q (w 0xdac23b872f08da 0x182441586130b22 0xf3c46f860b1122 0x156c28280050d32) (w 0x82448d402b89ea 0xfe417786d9112a 0xac39383b90e52 0x1ccc23b872f06d6)) (q (w 0x36c00286990dea 0x156c282846d079e 0x27a423f402b89ea 0x1b64156854d0a32) (w 0x1ccc1dc872907f2 0x156c28283ed0dea 0x414432406f89ea 0xb6c1b580798cc2)))) (q (q (q (w 0x11b41e780050d32 0x1cb427a855b0a0a 0x124c404408d8056 0x1bc0468726811f) (w 0x94015c0db0056 0x27744d4808a804b 0x184c16e82d70b22 0xdb402984230cc2)) (q (w 0x824236867902b2 0x1ccc2b0806f8a0a 0x1bd439887230de6 0x1c8427c8025006a) (w 0x1b64002869908be 0x36c015873707fe 0x1bcc399806e8117 0xd437a87310e46))) (q (q (w 0x117c39084f9004a 0xffc36c80050d32 0x1be06d802b0e6e 0x149429f829f0455) (w 0x12643f687fd0606 0x182430389090936 0x5641b8842311ae 0xfc439887230de6)) (q (w 0x1a6439083f707f6 0x142406d83ff000a 0x22c39a802b0e6e 0x1ff4181853e811b) (w 0x108c46b86071212 0xa6c04587350a12 0x1ac22f80f1028e 0xffc36c808d0cf2))))))) (q (q (q (q (q (q (w 0xfb4012802b0e6e 0x286448940cf81b6 0xedc2788375047e 0x1aec031807b0082) (w 0x1a6427c81550206 0x22c39a8509000a 0x203403782b7056a 0x1ac22f80f1028e)) (q (w 0xfb4012808d0cf2 0x1cdc1ff86d90e66 0x9637a80db0056 0x7c4012836b019d) (w 0x9606d802b08be 0x21fa015c55b0a99 0x960028699004a 0x25d2037c0530ba1))) (q (q (w 0x21b4439408b80a6 0x91c29f408d8fce 0x941e0872a819f 0x144c2869881a3) (w 0x9439583bb0e52 0x14c517810881b3 0x1cdc461867902a6 0xe342f6859101b2)) (q (w 0x34439380a506ee 0x1aec39a83bb0e52 0x1ccc138828b051a 0x1cac00286990dea) (w 0xaac15f40d9804a 0x22ec47240db8aba 0x28842c6410f89d6 0x53404b836f0212)))) (q (q (q (w 0x1c8436c81d901ba 0x152415687db0956 0x1434c80530a9a 0x11b439988c30cf2) (w 0x82c2ae84f50a0a 0x9439580db021e 0x162206dc6f501b2 0x35c0a681091462)) (q (w 0xafc50986d9012e 0x157406c83ed0816 0x19e4002869900a6 0x1cac37a87331186) (w 0x1574161410f804a 0x36a08ac0250e56 0x1ca406c8115021e 0x36e012872b0776))) (q (q (w 0x1cac06d83c10e4d 0xa5c16140db804a 0x5240348138821f 0x19c35d805f00fa) (w 0x10941ee800b0e7a 0x263c134826507b6 0xb0c32781fb1136 0x1f5c2fc8599142e)) (q (w 0x43c40686d9080a 0x36437a87330536 0x1ca406e80db0e6e 0x9439585650776) (w 0x2852005c0050d32 0xb6c499405f81b6 0x1d4c39784770e5a 0x25c282836f08da))))) (q (q (q (q (w 0x19e40ec84e500a6 0x1b64104880d09b6 0xafc005873500be 0x1a6437a873301ba) (w 0x1ca41bb80d9000a 0x9439585650776 0x2e06887270e42 0xe3a012c9170a7d)) (q (w 0x19e16d805f92ae 0x174c18581010751 0xe3c2f185e90fce 0x14c464406986ee) (w 0x1a64005887e80fb 0xddc49f4005800a 0x10a423784368017 0xfbc1be8a2481a3))) (q (q (w 0x36e06e83a881b3 0x108a080c42d09e5 0xe241e3410f82aa 0x4e62f489b4822b) (w 0x1dfa09ec4ab10f9 0x20ac4da41498ac2 0x54447441818be2 0xfe40a58a248307)) (q (w 0x9120ecc0e10367 0x10243c141f182fa 0x8ae026830a842f 0x128c28982910a61) (w 0x8ee2b082be8473 0x21c212bc05d0219 0xdac1a242658aaa 0x1d9c0c080da856b)))) (q (q (q (w 0x11cc46787768303 0xb2410f84de8607 0x1c8a185c5090596 0x1412195c9a508fa) (w 0x1dba1a3c55909ea 0x18b415a899d042e 0x11b416381390ba6 0x10e209cc47d0ee6)) (q (w 0x5b40be877308e2 0x1cec10e8271047e 0x142418586450a4a 0xb24282855b0f06) (w 0x17a431082cb058a 0x178c39188670cba 0xd642614217936a 0x66623384610332))) (q (q (w 0xc2e25082e7088d 0x13221e7c4751349 0x26921e9c4350fc2 0x1dcc23a83070b72) (w 0x15321f3c2c5058e 0x13d41f9c54913f6 0x23fc284814887fb 0x15c0d7441187ee)) (q (w 0x117e0ac88e8884b 0x17fa26dc80d0575 0x7fc1604527843e 0x10b422345598356) (w 0x160e0f384a88ad7 0x114c31785d50689 0xb240c0458d88e6 0x1d441dd876b058e)))))) (q (q (q (q (q (w 0x6061e083c50d3e 0x1e0c3bb84731335 0xb2c16384f509ee 0x60415a876e8b27) (w 0x1d9a15ac5d308da 0x12ac44c81390772 0x26944ce84530f06 0x173c2e687df10da)) (q (w 0xb2c16384f9068a 0x6043b7836b08da 0x11ec3bb847d0ee6 0x144c52141398e46) (w 0x13d43ef886d134a 0xd143c185cf0b9a 0x1ddc09c876b1162 0xdac391847b08fa))) (q (q (w 0xb1c23682b50bea 0x6043b782cb0592 0x21b42c985048273 0xc0c1a242b58272) (w 0x1dbc1b582b50b9a 0x1dca09cc1390302 0x1ddc255887d079e 0x1f7c33584110a7a)) (q (w 0xb1c1d285f1118a 0x6043b783f70592 0x1dfc2ad87830a12 0xd1215ac1390ac2) (w 0xdac3e684730fd2 0x1f7c19543038592 0xcae23683450b9e 0x10b402686510e45)))) (q (q (q (w 0x174c3bb873b0612 0xf9c2f4821704aa 0x1d9c1df89b50d3e 0x1dec163832b0772) (w 0x1dac27c8751058a 0x1dbc1b5851d056a 0x12b42c641818302 0x91210bc2cb058e)) (q (w 0x1284173852d0062 0x5f41dc8447088a 0xc2640f8542856b 0x4e609c81810291) (w 0x52622383990485 0x4c20c0c9ed0be1 0x2d432b432b817a 0xf3e04b810c868b))) (q (q (w 0x15221f3c0c10485 0x47413744098812 0x10461cc8446823b 0x12a157c2af12a1) (w 0x130a025c2fb00d6 0x89411f406b83fa 0x83c42144a182fa 0xa7414f884a8a5b)) (q (w 0x115c0fa81908b1b 0x126429041f588a6 0xc3407e84208b27 0x166628489fc81fb) (w 0x15ca2e0c4731475 0x18d22e8c09f015e 0x1abc004800f0026 0x79c13081c68baf))))) (q (q (q (q (w 0x1492130c5330a5e 0x10822fcc50904f2 0xd6c260464f82a2 0x11f43794657840e) (w 0x117233cc70b0cbf 0x20a41d5445d86ee 0xeaa34cc2ef0fca 0x1a64387469f85d2)) (q (w 0x225235dc15f08f6 0xbbc22b46d986d6 0x1c9e0b1815f0e47 0x124c4d088030a41) (w 0xb6c21c472d8e16 0xe9a3a8c16302ba 0x129c2984753906a 0x12841edc3db0ecf))) (q (q (w 0x83c296898f04d2 0xa3416182bf052e 0x158c389815b0de6 0x1c3c1fb86988ee7) (w 0x57c27a84f70e36 0x16fc14d82528ef7 0x1f9438d863104ca 0x1aec38783ed07ee)) (q (w 0x57c3bd850508f6 0x5241e3463182c2 0x5f428284e309ca 0x374318870b08fa) (w 0x1c1c07a86fb073a 0x35412941498ee6 0x152c207829b0daa 0x12b438d85130a92)))) (q (q (q (w 0x16fc43684550956 0x1c3c3a886250c36 0x1bfc23e847b0e16 0x1c0c27c83b90a0a) (w 0x58c0b0815f0292 0x524381440f8df6 0x103c236850509f2 0x103e1e186fe8293)) (q (w 0xdac31785d5065e 0x1c2c38787e505de 0x1c1c0af847d08f6 0x1a541df87030ee6) (w 0x11cc39345498292 0xbbc46e85f50c5a 0x1c6c38786ff07ee 0x141427a84f70786))) (q (q (w 0x1a541df87030a92 0x1bcc3b987070292 0x12e02a804a8293 0x10620a4c5610291) (w 0x2fc122454987ee 0x18c62bd870a8c4b 0x18c235dc33705cd 0x18c6379815d08fa)) (q (w 0x156c1dc85050dfe 0x1dce27c81490e2e 0x1c5a3bdc86d08a9 0x25ca318c1490c62) (w 0x149429082710922 0x1f8604b88f28eff 0x1adc14581f112e2 0x197430788df02aa)))))))) (q (q (q (q (q (q (q (w 0x1c2c379817d0efe 0x1a5437f86310af6 0x14240ae83bf0772 0x52438b87730e36) (w 0x18c41dd87068c63 0xddc1e086fe8c63 0x1dce0b181610c8a 0x34423688cf0e1d)) (q (w 0x124c3b9861b086e 0x1bfa3b9c16302ba 0x37438d870f0016 0x1a5427a84f70782) (w 0x15940af83c50a0a 0x18c4381865f0fd3 0x14c4cf465f8df6 0x19d437f869506de))) (q (q (w 0x175446183c1078a 0x10dc28486230e36 0x197c38584930ee6 0x1c4c0ad87e908da) (w 0x1c5c37d816302ba 0x159431887030292 0x5841bb85fe8cbf 0x21bc393467582c6)) (q (w 0x11ec385870f0926 0x57423686f308fa 0x52438b86ff82c6 0x23fa3b9c6310e06) (w 0x1c3c3f4c50907ee 0x20d627a84f70e36 0x1424421c55b0e35 0x196c41a85050a42)))) (q (q (q (w 0x10dc30d86210ffa 0x1c0c0b1815d0926 0x52438b87730c62 0x14120aec65f0e0e) (w 0x210e284865b9086 0x14f447f813d0e1d 0x14241fb889d10df 0x14142ad871b06d6)) (q (w 0x197c38381490e2e 0x1c2c3b986310e06 0x18ac393415d82ba 0x13dc41a870f0cce) (w 0x1c0c0a4871702ba 0x57632f87070c62 0x1424393c3f70a79 0x1bcc0be877e90e3))) (q (q (w 0x1c2c43786650fda 0x14240ae877308ea 0x1c0c1fb81490e2e 0x52632f87070c62) (w 0x1dcc0a488cb0e35 0x111c19b88a48293 0x9fc250415d888a 0x118c1aa82fc8c63)) (q (w 0x1bce41a87068cbf 0x1c2e34a82550df5 0x103e0a486f7081e 0x1bda3b9c19705f9) (w 0x1bca3bfc14904aa 0x14242ff8665078a 0x58c0b084f50e36 0x1cb20b1c40f06ee))))) (q (q (q (q (w 0x21c44378419098e 0x1994304850907ee 0x131e1e287070cb6 0x103c26388430ce9) (w 0x1a520b1c6ff02c6 0x58e37d81630efe 0x1d44311886711d9 0x131e1bb846d0cf2)) (q (w 0xbe436a82a90d6d 0xf1438382ef0be6 0x13d427b871b0e1e 0x57c263850509c2) (w 0x1bdc389815b02c2 0x58c38b83770292 0x158437d877f0d2a 0x14ca0adc1630e2e))) (q (q (w 0x56c207415f87ba 0x58628785fe82b7 0x1c0a0b1c1df094d 0x1bdc385815b077e) (w 0xcc17341498292 0x56e026830e8067 0x24408d81e309e5 0xb2c215409184da)) (q (w 0x9b616585ca8237 0x8e2154c2cb0b91 0x13dc04042398aae 0xae27a802a8103) (w 0x12a080c4f70201 0xa2c195404b81e2 0xbe6237899c8597 0x45a195c5131331)))) (q (q (q (w 0x13ec31941178902 0x10ae38689f0881f 0x1562263c3f71465 0x5543bc450f841e) (w 0xad623e82b48ab3 0x119623284e308d1 0x84a195c5550655 0x252c136421387ee)) (q (w 0x7540fb82590b52 0x26ac29087d30a7a 0x1fb42ff85df0cd6 0x2243eb85f1118a) (w 0xddc09c822301be 0x9642d440898292 0x1f4c29e81d503ee 0x1fb433589ab0a42))) (q (q (w 0x38c1d485f1118a 0x16142c3856705e2 0x275a0fbc1490272 0x14843e981d504b2) (w 0x23143f6866b1356 0x16a2111c1490be2 0x194c4e0852103aa 0xa7c2ff86450cca)) (q (w 0x9b60a4824f04b2 0xc4405881250bc1 0x1fb42ff89ab045e 0x9b42a086650cd6) (w 0xe9417582ef0552 0x15b42b885730446 0x7dc09c80e301ba 0x49408941f78292)))))) (q (q (q (q (q (w 0x96425985d90792 0x16544d587d30a7a 0x222c11187ed0cd6 0x7dc3eb85f1118a) (w 0x217c1bb81390112 0x22616b82dd05b6 0x93c2b982a90c89 0x1f4c17882ef01be)) (q (w 0x1f9c3fe83a5074e 0xe32089c1490272 0x194c2f185250112 0xddc16d82dd0226) (w 0x16b424982a88113 0x96414f81d509be 0x148429282ef049e 0xe941d387d31382))) (q (q (w 0x219c3f387fd0cba 0xddc044838b0bc6 0x24c41c540898292 0x2342089c37705b6) (w 0x34c1d441258b22 0x6aa069c2ef06fe 0x37449441f788fa 0xdac2498a448447)) (q (w 0x9661778452849f 0x1ed4457426d8852 0x237c3b486088793 0x125421a44698926) (w 0x161e26c82d909bf 0x1fb441588f90715 0x159c2c280b08b2b 0xfe43d140b18292)))) (q (q (q (w 0xfdc378456787fe 0x11922b3c5670dc6 0x124c5074585897e 0x24009864a8b93) (w 0x22622e5c68b001e 0x38c05845df8aaa 0x3ea2f0c0dd01be 0x73c08b40fb89aa)) (q (w 0x23fa08bc4c9099e 0x240c2a14633903e 0xca424b884a8cb7 0x19d60a48439086e) (w 0x1db2000c1490001 0x5242b946798292 0x15b60a4856c8ae7 0x16aa2b8c1490ae1))) (q (q (w 0x5242d645ab8292 0x16a60a485a88b5b 0x19da0dac1490369 0x52442546778292) (w 0x16360a4858c8d17 0x1a920a4c1490ba1 0x1ec22e8c3b90786 0x10d234ac47b08fa)) (q (w 0x1a8a35bc68b05b2 0x17462e88787077e 0x1b5628284f50ec9 0x6462d485a30321) (w 0x282a379c36b099d 0x13dc3e046f78852 0x3c32346fb89ea 0x1bfe3d580130012))))) (q (q (q (q (w 0xec2ff822f0161 0x840938433010e 0x149429083a50fae 0x1fb4445838d0716) (w 0x21c433286671056 0xddc09c85090b32 0x15cc188403b87ee 0x2c649d82c2810f)) (q (w 0x221c1e583590bad 0x206419d8557145a 0x49e27a828d136e 0x1f6c0ef85570585) (w 0x26dc3578697024e 0x28c3614127851a 0x59c482422f8152 0x16664a484348867))) (q (q (w 0x13f40cb82fb08cd 0xfd41f785da89fb 0x1c1e16b80868e07 0x2761c580ab013a) (w 0x2ae27384ef04dd 0x1414137c47b0e65 0x1d82385c4f7056e 0x1c4e2eb870f84aa)) (q (w 0xc6422180330889 0xbf2019c48d0912 0x12423040418082 0x126246848b08c6) (w 0x14c2235c2fd08d5 0x22238bc489091e 0x104a044c50907ee 0xc7c3e489e3055a)))) (q (q (q (w 0x124c1c8471b8646 0x13d438d439184f2 0x1e7c1bb82130f92 0xf141df87910dfe) (w 0xc8c18f83190786 0x1ef415b872d8536 0x14243fa47518e16 0x1de625687ea8edb)) (q (w 0x175a3bfc2550e95 0xc7c191875104aa 0x255421a47eb8632 0x25c02982db0212) (w 0x68c2e58245029a 0x1fac3a587330432 0x1c2c3de84290566 0xab4376876101aa))) (q (q (w 0xc7c19187510bae 0x5363e488cb0632 0x1e441dc83c10e35 0x1de43e484f5029a) (w 0x1ef415b829b0416 0x1c5c3e284930e16 0x1ef423782b70566 0x20ec3bf414d8e16)) (q (w 0x70423e84450ec2 0x175c2468489038a 0xc6418f83230ea2 0x536399814d0f6a) (w 0x68e22582d50725 0x1a2a0e2c3b90065 0x13d42a542b38936 0x158438b444b8ab6))))))) (q (q (q (q (q (w 0x1f1449c87168e17 0x53422541c18382 0xf920a6c48f0916 0x14bc1918319078a) (w 0x1c2c149848f0912 0x1c4c1e187c50ac2 0x1f142b081c10e96 0x1c2e18c8323063e)) (q (w 0xc1a389c5090b01 0xb543cf875185de 0x122423e8443038a 0x1c4c1e4477f891a) (w 0x18f43f688910efe 0x11cc1b784cf0c76 0x12b4191831f0632 0xc64191831f0b96))) (q (q (w 0x1ccc10c820b0f92 0x1ef20a6c70b029a 0x1eaa2e5c14d04de 0x12404082fd0776) (w 0xc7c24585cb08c2 0x5343de84f7091a 0xf1404086fe8093 0x172e1e18790829b)) (q (w 0x10da31ec9670735 0x10220e8c1d103aa 0x756245848f09f6 0x1de2204c4f510d1) (w 0x38c4a6470b88de 0x39412b477985ee 0x16742d4477f8166 0x139411f47eb82e2)))) (q (q (q (w 0x18de2d686368feb 0x5343de872d0581 0x1234191831f0632 0x1b020a6c48b0092) (w 0x37443886671116 0x1f243cf84ad07ee 0x10d218cc4f509f2 0xb6c04683238c36)) (q (w 0xbbc25684930852 0x1ef43e487b508e6 0x1e7c46783470066 0xce1e087910776) (w 0x1b060e0870f0e95 0xc6406e80330f55 0x13dc27c87bd0f3e 0x1a2019c6c10a0a))) (q (q (w 0x1d82034c2db05de 0xce0a686af0066 0x19943da882b1181 0x12241bb88710076) (w 0x122c04087bd095a 0x1eac2ad87c9091a 0xcc2b087c50aca 0x1abc1df879f0b96)) (q (w 0x11cc07e83aa8077 0x1ed207ec36b05de 0x7141b58473011e 0x2043de84ad0a12) (w 0x156c3e4848d0916 0x15843e285650f56 0x183c07e408f8066 0x199c44588910cd6))))) (q (q (q (q (w 0x3f61fb84ad10e2 0xec07e808f0f3d 0x1eac3e280810f7a 0x156c2b285610f92) (w 0xce019848d0916 0x169201dc61d0c11 0xca047c1f50ae2 0x188421a40fd84de)) (q (w 0x290c49687c8829b 0x23b42f187e710da 0x1e7c3c882ef06ee 0x11b424783bf0786) (w 0x112a0e2c4290066 0x122c24787c90e36 0x124c1b58a0e84df 0x189c13882c28633))) (q (q (w 0x136412c40498092 0x222c315848d8f9a 0x15c61fb88710cce 0x16961ff814f0c65) (w 0x3f43de85010389 0x716019847d0f6a 0x1e4420e82db0075 0xfb437683b9029e)) (q (w 0xff422582ad04de 0x122c24787c909ea 0x1ed407e846d063e 0x1abc360841508fa) (w 0x1b0418c8033038a 0x1ef423681c50d5e 0xcc23e87b501fa 0xec1e287aa8077)))) (q (w 0x1e440518068838b 0xeec1ec86cf0f3e 0x1c5c29782930e96 0x122424787c50382) (w 0x1ed407e87bd08da 0xec3d5803308fa 0x34c1c50d5e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,168),(4,1053962173398220933),(5,4685936913318305644566),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,1616862093402554430),(21,140204511576254),(25,1925352),(28,13208337187768711176199),(29,140753260322913),(32,117661570228361),(36,77379922997076789736284198),(37,8523364128893101547655),(47,267426484283635822124312592404),(51,32644834507279763442909204),(52,140753260322940),(53,139654017433777),(55,4685936913315822510097),(58,131401304367238),(60,31435650361180611550642201),(62,1477237857079992337),(64,1071984270166999137),(65,127006949040225),(67,262470492037476332790507159556),(68,4686035998007800537143),(69,1477237856945774609),(70,124825649627337670324174870),(71,59485062437019034444379789088444694532),(72,5152356035464600899817050412916891),(74,968373436358566035),(78,56494339979131811446129343967487238150),(85,1022421581635739802),(88,9445786904820796637341),(103,14093884496544365207591),(104,1603340847884836900),(105,1540287703248216083),(108,436899197472735254),(109,12617964804669589348377),(115,689133764974657566),(118,140754468339869),(121,188572754493520),(125,1720444882952806479),(126,1925351),(127,572025878931578967),(128,1126026915805282482),(135,1585320400517308441),(137,3837377678728411873288),(138,123159664853077),(139,61147003097275227364555517762478899266),(141,222108194734179),(142,75564874335441879278280851),(143,3468379745757912358932),(146,15975551421770813849608),(147,1148557005348339736),(154,68916889132202542184505492),(155,77380661348778228520837277),(156,67),(158,127008961847393),(164,15089819494550180372486),(166,15680218908594258329668),(173,1477256001304002628),(174,76170886956420410062962824),(175,9445872513899069669533),(176,15385156568508619440178),(177,130307430383793),(184,1315079681447600132),(185,1315106069726666756),(192,12654952880505891864644),(193,1585320401456848913),(195,125355601207437),(196,1026919682631049348),(200,32038674285319895036256262),(204,628947897455209185317934907527),(205,76775202224713441028612180),(206,126455515504774),(207,38388006945228844958466096),(208,3579091736498079531030),(209,102767402575407289396273172),(217,3579060208549291597846),(218,1751958533056086060),(221,4686022487209387999264),(228,9445786897123208568977),(232,13134550210374361653293),(233,1315111018065862660),(234,1153061708111814871),(236,3579060208550902226973),(237,9408970012502665863330),(241,1144052860663316666),(248,1031427680908943508),(250,886453928013460644046087569414),(251,1031421083033845924),(260,9445786907568770375825),(265,4685936918815998361662),(267,69825901232195),(269,1531279404347662361),(273,3800421139084684238868),(277,1477256001303920708),(279,954848886466486293),(284,140204712960173),(285,16980099260),(292,129757876101316),(295,563005485268566048),(299,761192459732680849),(300,13208364209916567371863),(303,12654961887705280823366),(304,633901773896631326170330546338),(305,8560320698775009263749),(306,140204712902846),(307,8191070527389523140750),(309,1053947328648847525),(310,13208364209916567396439),(315,1711436586065240109),(322,8633927506343123763357),(323,9335106447525834768546),(330,123151745196057),(331,1153060604975915181),(337,272378244514564324466885181462),(340,224307217989731),(343,77078245219249011094184093),(345,2535571103424878000936832075251758),(346,77682818994189795419660457),(357,990891434361176217),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(370,7674638263315883761806),(371,116561924366468),(380,1612358492500041798),(382,117661570228358),(385,463924094242054211),(388,38387453493361538668937248),(389,76473118411324070242320516),(392,15053020595190753755202),(394,923326993851793540),(397,932334193106534532),(400,986377388634980484),(401,15200603562677809987652),(402,15436906723),(405,140204712763580),(407,1477236208819634246),(415,8560320698774472663204),(417,13208337187768711651407),(418,1031423831812808851),(419,17114661089),(421,29319919505397767626555414),(422,127008962543725),(423,139654017458350),(425,1044961022799618212),(427,74357719601440902302195838),(435,193520556679200),(449,4612172453921891582012),(451,981902380739747986),(456,2535558722513623052041774440882196),(464,9445786911418671710353),(474,2109625640725028670359478737354774),(484,1026940575633997924),(487,84122706968597),(489,33249445004552116728627268),(493,633901773896604307323358773420),(499,959366238378950809),(501,1540287703248683030),(505,77380661420849021262217422),(510,9445881521098660233422),(515,1053946228801650850),(516,17114833128),(519,77380661434351023514378446),(520,8560320698775009263765),(530,8560081976655523029127),(533,9445759885970804342800),(535,80273342496875),(537,8634116660276118233255),(549,140204511707326),(557,1477256001304002630),(558,3800484190580992409622),(559,1585320401456799761),(562,1071984270166769830),(564,4612154448320481493024),(565,609138438938087858917432672390),(582,108211478923908868997890135),(590,114861087508177387602190381),(591,4686035998008270110752),(592,1031427681311695017),(594,13134568226422340083780),(595,130307430383788),(596,138554371571884),(605,13503584176538181550126),(608,131407076245678),(609,139654017433774),(611,38388006895679902000275509),(621,8633922999994583105695),(623,13134550210374361784388),(638,8560329705974398263431),(647,1153049059701104804),(653,139654017376430),(659,15385134050509878386741),(660,114861087508179586827198532),(662,1053944579265732770),(676,1585336894333050960),(679,1153061708313116862),(680,1035914782559625239),(681,186926976639058),(684,3579051200253008257049),(691,1144031963700273247),(692,138546787033113),(693,1044962122512498852),(694,1787965337157812228),(695,3136306818988283953160),(696,38388006954236044213231703),(697,1842008532686258180),(698,9924825742699498405954),(699,1878069769795043388),(700,37783433305411991298629661),(701,68726255427620),(702,1391681010038964244),(703,3547445),(704,208915598884965),(705,138554371571901),(706,9408884439712303276198),(707,1603338648727216205),(709,210474592166713568188476604424),(710,2576128490155799620174094440783916),(711,3514649),(712,3547417),(713,208915598884941),(714,15385147574503101579341),(715,3547421),(716,32644834507279762436161544),(718,3252517),(721,3252519),(722,38387896242242554729586713),(723,14499618272979467206722),(724,1783483730447679532),(725,1819512527466643500),(726,1842030525603495980),(730,3350833),(731,572025878662799391),(732,2924873),(733,74357498236005667501834374),(734,4612235505416387600413),(735,3547447),(736,196819494387791),(737,257520848090832964249144467479),(739,129661131499822509671890969),(740,4686036001857165107280),(744,5772050456),(745,3481929),(746,3514697),(747,981897982155882520),(748,14942340130748496445506),(749,14610298737421724516418),(750,8265136760400524206236),(751,1148557009711120606),(752,215421516141055859897210675204),(754,2941269),(755,109413085282471),(757,23623114846),(759,99517748977817),(761,314463067140644518311135330335),(763,13208422760010325221446),(764,1711437685778194461),(765,92368775725188),(766,1026900988382969956),(767,1878068121400131634),(768,954843394345042004),(769,1535796200598241340),(770,1134987379439861884),(775,3514721),(776,1143994578694602878),(778,963850593599782998),(779,80273342496822),(780,1035908187637710950),(782,15385147564608570695748),(783,3449189),(784,3481957),(786,846776246755074181),(789,3449191),(790,3481959),(792,125906632220841),(793,38387896242242555669512224),(794,684627416702812184),(795,1652879341253935148),(798,7221082576900328431826064871538724),(799,3481969),(800,140750240473255),(802,1860053722890649650),(803,1008886589873487968),(804,810728206269186100),(805,657604719426961424),(806,83572548050968),(807,12986944728737794744337),(808,76170960743396705706516616),(810,3023201),(811,16040902799),(813,38387453524886736060530736),(815,609136625549358436973200851078),(816,3837359660480470450184),(817,1035926876180766772),(826,484579704875981214396874133141171615416356),(827,119998505593084561080893444),(828,262468981064678267941168398340),(831,1035926878865449012),(837,262470492037476332793191841836),(842,128104446869604),(844,3800484194429417340950),(847,1540340480276619286),(848,1144039658134085701),(859,3969679664935341329451999059053977205614166060),(861,130306356584580),(874,140753058644022),(876,468427692258361352),(879,711649014467035166),(889,1657385142991986736),(891,31435871794169839821815828),(893,16576921702),(895,1008926177124515936),(897,119687567288493311217205314),(899,2150158272886700103058918511525892),(901,4686036001307274756144),(905,208915733127269),(913,13208337187768711700518),(914,1153061706769121439),(915,14093884496544365551703),(926,103366241173637),(936,12101532543345400348740),(937,115465033918161135642271766),(947,77380587633862829074251948),(948,15385147566807795408932),(950,1720444885033345086),(952,140204712829085),(953,8523359645637123842215),(954,1477237858892283912),(956,886468435123296013547863326727),(957,15237506058024618049574),(958,126037453485805520191922244),(959,6235715655576511996049),(960,130307430523045),(962,9445872512250003554485),(998,1540287703718486098),(999,12618036870511105556559),(1000,846776247090651269),(1001,1720444885033271358),(1002,14093884498192558907423),(1003,1540282755446382614),(1004,14021056788619290386500),(1005,1148546560659128482),(1006,1720444882952806462),(1007,3416421),(1008,574473397570256378651057537109),(1009,12618009843414641926169),(1010,1612345298226176038),(1011,3383639),(1012,14093884498193163231319),(1013,32038674276312695781498884),(1014,3416445),(1015,3121505),(1016,4612235516962065334352),(1017,38387896264764402701156432),(1018,135802303979684),(1019,140204713017564),(1020,186922815889428),(1021,7748766872050519959116362566647870),(1022,3383679),(1023,3137917),(1024,4686035992508430213151),(1025,3121509),(1026,12617964806318856790047),(1027,3121521),(1028,4612235518062315241552),(1029,17247993952),(1030,1053947327709200543),(1031,13208364209916567396422),(1032,140204712886460),(1033,2810197),(1034,17248010364),(1035,13208364209916567248966),(1036,140204712886453),(1037,2892119),(1038,3137889),(1040,1544781406935744532),(1041,1535780805556174880),(1042,1932097572764778528),(1043,9445881521099733917855),(1044,2941271),(1045,3416405),(1046,2892117),(1047,187473242751008),(1048,3579091736498885148704),(1049,3449173),(1051,1720444885033402430),(1052,1153061709319864508),(1054,4612235504316674703380),(1055,3984965147614192730144),(1056,135802303979668),(1058,16576921686),(1059,563017030879158366),(1060,3023207),(1062,103366240968851),(1063,117110606307475),(1064,436900846740611094),(1065,846776247359185044),(1066,1153060609606779061),(1067,140754602557599),(1068,1148541610709139598),(1069,633901773306272447823716139170),(1070,1720444883556876350),(1071,4686035992510107934751),(1072,2924885),(1073,257522057164249056065618214932),(1074,3579051200253008281620),(1075,3514709),(1077,127554691555464),(1078,3383655),(1080,14093884498193632993367),(1082,8560329678483520290951),(1083,1044934630963486856),(1084,15237582613719651172374),(1085,1044931332160143496),(1086,130857387728993),(1088,12617900199),(1089,141301472280660),(1090,8191322752061084524686),(1091,9445881522749001416894),(1092,628941247698974383220349649038),(1093,3449175),(1094,1724930340168548374),(1095,1724930340168548422),(1096,3449161),(1097,1860056473280561246),(1098,3837359660480604667912),(1099,31435650401713008331194376),(1100,9445881522749001547998),(1102,210562987049040),(1103,9445786912517847793809),(1104,702608274738061333),(1105,76170960756909156876255428),(1106,9298226493818341236872),(1107,1531271707766267929),(1108,229256563998780),(1109,194072191909948),(1110,4612235510913610252320),(1112,12618144956902162448454),(1113,2793801),(1114,1535784652907266116),(1115,9445881512299748147345),(1116,8560081976655388745861),(1118,1589840495638200382),(1119,4686035998007330529311),(1120,102767402575407293557022802),(1122,3514711),(1123,103366241001619),(1125,2089192),(1126,1531270608053510173),(1127,17181769959),(1130,209463475306528),(1132,117653515968537),(1133,125352715067446),(1134,1540282755446382662),(1135,23623114784),(1136,4612235510914549776416),(1137,116553870123033),(1138,1148555905367113890),(1139,9445786904819991306397),(1141,186923755413524),(1142,186923755413586),(1143,810733700538114069),(1144,3121493),(1145,574473397570256365456716374036),(1146,1026919676791791668),(1147,125350030385206),(1149,3837359660480604962848),(1150,810727104274112564),(1151,1720444884832018526),(1152,454916894383194144),(1155,16980558056),(1157,139646432878617),(1158,1477237858892300356),(1159,257515709270439689015296950280),(1160,4686035991410395021332),(1161,4612235516961259929620),(1162,940942028867007175288410374204),(1163,3137895),(1164,314473646274691918429740843030),(1166,16980443367),(1167,127008962560166),(1168,9335097462319832473764),(1169,1585320401456832537),(1170,25692699076967891776733192),(1171,117661972496481),(1172,463918596079403028),(1173,9445881522749001547966),(1174,12618144956902162473030),(1175,711616573504430103),(1176,1535784652907249672),(1178,188571949088788),(1179,423386199433068564),(1180,103915996954748),(1181,1053946228331790493),(1182,15975024496765919461384),(1184,38388006841633956014825497),(1185,1711436586065633340),(1186,99515734925349),(1187,15053020599039849799746),(1191,1544791851490902024),(1193,14093884498192089145375),(1195,12581165904211053658180),(1196,7221171720671603667255883295662148),(1197,9076870067985174544455),(1198,9445786911417061073041),(1199,9445872497403912167572),(1200,140753394696365),(1201,75564874335441879278280861),(1202,9076843046387410083975),(1204,1035944471051493460),(1205,1035945576267300947),(1206,1153060604975792276),(1207,4686036004056255299632),(1208,124807187701924),(1210,1477237856945709064),(1211,124806717800596),(1212,77380661420849018577494191),(1213,17181409343),(1214,17180385341),(1215,13208364209916567396390),(1216,9445881521099733065823),(1217,1153060605445234797),(1218,38388006850642804537008153),(1219,9445786904820662419615),(1220,105011816611870),(1221,1139539361270186146),(1222,130307430523052),(1224,1135032458745126981),(1225,14093884498192089202719),(1226,140204712845471),(1227,14093884489946423025695),(1233,13134644787616005505092),(1235,1711437685778587708),(1237,25502392427),(1238,208915598377019),(1239,208915598368797),(1241,1720444884831576111),(1243,140204713017532),(1244,1603340298196131876),(1245,13134568226422474448964),(1246,13208337187768912715823),(1247,103915996545052),(1248,210015244607582),(1249,12101532540045589946385),(1250,76170185763930494244798588),(1251,1720444884026376251),(1252,981902380337037398),(1253,31435650401713008196976648),(1254,208919893893245),(1255,15385147564608570400813),(1256,12101532542244747280389),(1257,14056905430107817787460),(1258,37783433354957087979618372),(1260,4686035998008270094368),(1261,122408425186410819356295234),(1262,119688342092277903713206338),(1263,8228216247351033626654),(1264,13577366645385034596400),(1266,12617949347),(1267,138000857333908),(1269,99516809453716),(1271,9445687828371732676624),(1273,208915598770267),(1274,194069507112980),(1275,3579091735399373209620),(1276,1860056473280561214),(1278,4686022494356415168544),(1279,7895918079571503816727),(1281,196268530483268),(1282,1148548762434330850),(1283,37783433354953239218593817),(1284,139104798285972),(1286,846776247694631065),(1287,4686036004056255488080),(1293,619044376919506660841263349906),(1297,124825428261900238379860023),(1298,3579091736498884837398),(1299,17181761765),(1300,130307430326444),(1301,572025878461530172),(1307,3800466176178926116886),(1310,4058752123909030936608),(1311,193520556310545),(1312,12617996332616766644255),(1314,4612172460518827065376),(1315,193520556285969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722930,get4 s2722930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc16d8a230645 0xfb43cf87910ec2 0x123c1fe81d50782 0x1ef4214846d063e) (w 0x124c01d87ab01fa 0xcc23e87b500d2 0x19a4123876c8077 0x9b43b0862d0092)) (q (w 0x1ed423683b90f3e 0x1ef4256803308fa 0x1a401d87c901fa 0x1e4416d89d48093) (w 0xec3e485090092 0x1ed421480690926 0x1ef4019846d08fa 0xca01dc73301fa))) (q (q (w 0x1522019c03b0a06 0x16e4183403b86d6 0x1a2a034c4350093 0x23b2051c497092a) (w 0x23fa07ec52111e2 0x18ac12c41c1911e 0x23fc0e0866709b2 0xe3a0e0c2ef095a)) (q (w 0x74c21a41c585b6 0x12dc29e41d38872 0x9cc29141d587f6 0x142447f42478a1a) (w 0x133c0e784c884df 0xc661bb8594839f 0x115218fc18b0e45 0x12b447f832389a6)))) (q (q (q (w 0x1076071856c87b3 0x1df2244c18f0ef1 0x2bc2b6448b85b6 0x142418c8310891f) (w 0x4d225bc4010806 0xb0a09ac0bd0516 0x1912280c28d0ac6 0x49c359425d84ba)) (q (w 0x46a093c69b0d62 0x14be17582ef0bb2 0x1b3208dc11b0c89 0x46a1eec7a907ba) (w 0x1f6a08dc53b095a 0xcc0e3453b8066 0x1526019880c838f 0x19422cac03311cd))) (q (q (w 0xcc14245cb8066 0x189e01988a2850b 0x24ea203c033080d 0xcc13546518066) (w 0x1abe019895c84d7 0x262a360c033130d 0xcc14346cf8066 0x1bb6019889e850f)) (q (w 0x22da004c0330011 0xcc42d470f8066 0x3e019800e8e2f 0x822009c0330025) (w 0xcc0e442098066 0x4de01981368393 0x9821d0c0330741 0xcc29642618066))))) (q (q (q (q (w 0x136e01984da8a5b 0x10ca058c0330161 0x88412e40338066 0x97612686448443) (w 0x14aa219c0e50c09 0xafa38dc769128a 0x9fc29647238516 0xab42ae82c1057e)) (q (w 0x1a5c35986930d4e 0x1c6e3f6871a8e5b 0x14ea399c82b11d9 0xb04161874b8512) (w 0x101c29d82be8ec3 0x1d863b0820f042a 0xb0a3bcc81307d5 0x85429d477d8416))) (q (q (w 0x90a3c8c2bf0586 0x4323cfc16902ca 0x143c203445b88b6 0x3430b47ab82fa) (w 0xaea3dac011000e 0x1b223dec5490a5a 0xb023e2c6e7026e 0xa0c3e4c53b0a5a)) (q (w 0x155e2ab87910522 0xf6a194c3290991 0x14b438b86310a2a 0xa34280820f052e) (w 0x1ce4054869c87b7 0xe601c81f48a03 0x19f20fac4790ad5 0xbc41d4456b86e2)))) (q (q (q (w 0x1f6e21484388c63 0x23bc34880ad0d35 0x204e05486a8901b 0x1d82318c0e30c61) (w 0x124c21d481f8aba 0x7d60be81f4906b 0x1e44140828f0f91 0x2cc05d86468503)) (q (w 0x2ee45a838e8167 0x207a147c8a10d39 0xa1c29947c98f3e 0x51402181429077) (w 0x46608c87bc8087 0x10e08c85490085 0x192098c1190261 0x4b415d833d0432))) (q (q (w 0x19608c85490262 0x257a098c56307b5 0x3a40864145851a 0x8542a443db80ae) (w 0x1ef615f82c30ac7 0xa0c421c52d0d81 0x216e3de884b8522 0x1c1a098c9e50261)) (q (w 0x29c2b9470785ba 0x12d429f409b8136 0x65c23c81ac814f 0x5861548160896b) (w 0xaa6177894f0749 0xb6c383857302c1 0x83c328416185ba 0x233413c860290d3)))))) (q (q (q (q (q (w 0xfac41487e48c07 0x11ec32f846690df 0x119c28d84628cbf 0x203c41483ea90e7) (w 0xfaa414c7470cc6 0x60624984290302 0x133a43fc47d068d 0x264421c488f8caa)) (q (w 0x23c42c0489b8f6e 0x245c22c489f91da 0x57a450c4ad0eda 0x109c479415f8abe) (w 0x22be22b88a389a6 0x233a2f2c5e505f1 0x4f43a348b788f6 0x250a45dc8ff0a7a))) (q (q (w 0x214c0324807900e 0x227a429c28b0fa2 0x8aa461c50906ee 0x2394157422b8ba6) (w 0xdac41742af838e 0x23b2464c8ed105f 0x2723bcc3770ef2 0x182446f48d18c62)) (q (w 0x17de25685f691a7 0x12844b88921038d 0x6b40d881f9050e 0x235e06f87068943) (w 0x532472c0bd13d5 0x23b444f85e909a6 0x152415f414d8926 0x11ec40588ce913f)))) (q (q (q (w 0x23a622e88e78f7e 0x197421888db0a51 0x23b42f488670c42 0x10c41bb876311ee) (w 0x11ec25f8a0491df 0x23e616d814c897f 0x240e16d83770299 0x1d82482c47b1195)) (q (w 0x15c30249098ab6 0x642f0491b80b6 0xddc22e86f70552 0x14b448d81ae8033) (w 0x17bc11282270066 0x5d400c87bf08f6 0x4e41fb88e502da 0x1eb421889910e32))) (q (q (w 0x7c2f040198246 0x1f9c1c7843907d6 0x173c2e6882b0fbe 0xddc21482ef060e) (w 0x25dc25f8284803f 0x89450642a9848a 0x1222f0c285038e 0x109c2c2889b05d2)) (q (w 0x5d42f084bf032a 0x1efc23d82a902da 0x643e5836b003e 0x1c6409c8123017a) (w 0x663d684311322 0x205434682090ddd 0xec46481570296 0x1b44476882b0c12))))) (q (q (q (q (w 0x240c38c87ad0032 0x661bb83c511de 0x111416a84910705 0x7c44bb8271088e) (w 0xddc3ad847d02fa 0x16c2e5401f817a 0xd141ed89770c8e 0x2f43d286e502fa)) (q (w 0x12a2024c85f0112 0xf6c37342a9866e 0x5f448487b88707 0x12405e879f11ca) (w 0x7e00c801f078a 0x111c22281e70551 0x5f423e81f112ee 0x62c17788ae8093))) (q (q (w 0x21b425a81ad0eba 0xe3430b85e300ae 0xd140248097017e 0xddc3ad847d02fa) (w 0x194c3fe876c83cf 0x1f9c468838c8553 0x181c1f783f51056 0xddc21188310c12)) (q (w 0x1b9c2ad842a897f 0x272215c1570296 0x1fb41c685250a16 0x182417582f11056) (w 0xdac2158423097e 0xf143d280890f72 0x91402482710d92 0x1aec222409d86ee)))) (q (q (q (w 0x182421588de85e3 0xe34044882b0f72 0x16161bb86c90f4a 0x6c44b882b90f55) (w 0x1c24323805711e6 0x1f023d5c0890a12 0x15c25a81ad063e 0x11f4465431f8c22)) (q (w 0x178c43688a3063e 0x161423e87ab071a 0x25c05a80bf078a 0x79c09c8377013a) (w 0x232a04ec019003e 0xdac25f82ef0d2a 0x1e9404487b90856 0x2740be86c9078a))) (q (q (w 0x6409c801f03ce 0x115c21385ca803f 0xbbc1c685e310da 0x2fc30284b50f7e) (w 0x6b40c58049012e 0x11f40be83451236 0xddc00c801f0f6e 0x7e2b687028033)) (q (w 0x10d204ec85f0dd1 0xe3a05ac307098a 0x23dc05fc2ef0bca 0xb0a0f3c3770eba) (w 0x279411f82250a5a 0x235a18fc28d0ac2 0x1f3c1f5830707de 0xddc31882ef0f9a))))))) (q (q (q (q (q (q (w 0x197c0fe8424896b 0x28340ca84ef08c6 0x241a0fec2990bc2 0x280c4ac44bf88f6) (w 0xcac25389b68b0b 0x5942b0896c894f 0x7f22f0c019063e 0x7f623d817502ca)) (q (w 0x12fc3e0803b0f4d 0x1bdc1c7882b0c12 0xf14253837705b6 0x15042b0897a897f) (w 0x134c2f183f70ffa 0x218c1c786fb0f4e 0x13dc1bb82db0dee 0x25c11e83c5097e))) (q (q (w 0xc7c0ba816d0bc2 0xa841c144bf8032 0x1ec43dc85fd0426 0x28340fe84a7044e) (w 0x5ec0ba839d0532 0x22c20fec3c50f4a 0x992109c03b1036 0x20c414383ed0562)) (q (w 0x84c3dc842b094e 0xbbc34a89068563 0xddc0ec86e70562 0x1b2405e81fc8563) (w 0xddc1e287a50562 0x1e120fec17502ca 0x84c3d242b18abe 0xbbc504823d0562)))) (q (q (q (w 0x13d427b87b90f62 0xc7c25f875b03fa 0x12820fec01906ee 0xc2a109c17d10d6) (w 0x84c02d805705a6 0x7f423e817d068a 0x1db200cc0190712 0x1ff4322897f049a)) (q (w 0x36c358405790da 0x18bc2ff88c50a12 0x7f621482f90c52 0x2fe1bb82db017d) (w 0x84e0f3828b051d 0x7f204ec09d0f7d 0x14b4360809d05de 0x87411282130512))) (q (q (w 0xddc3cf82450486 0x14c2e9897483fb 0x8241c786890bd2 0x1c44355809d05b6) (w 0x25c0f380bf06ee 0x27600c856503fa 0x15943b6829b0e45 0x20ac33588a70d92)) (q (w 0xbbc06d85f1118a 0x1d6c3db87b10d52 0x27600c8377013a 0x79e0ca82110355) (w 0x233a0fec18b0359 0x84e23d82118aca 0x3e41c7409d813a 0x188c3f3886707d6))))) (q (q (q (q (w 0xbbc21a85990c36 0x11ec46d875d0852 0x23dc3b2869d068e 0x60207cc3770ec6) (w 0x1f2c35087c101ba 0x207a10ec3770d66 0x2014396424d8e22 0x1f9c12682ef01b6)) (q (w 0x1f2404b838f0bc6 0x87416d841506ee 0x1ee207cc21301f2 0x3e4386821d903e) (w 0x15c204ec019013a 0x1d8c3ac875d095a 0x936249806881f3 0x2741e3428f86d6))) (q (q (w 0x27600c839d0712 0x23a2158c57b0ec5 0xac42bd86b101ba 0x105404e816d0032) (w 0x29442986c88563 0xbe642f86e7012e 0x88c34a82110f61 0x1edc354821d05f2)) (q (w 0x59400c82b10eb6 0xe741c483c7013a 0xa34098409d8032 0xe741c483c70263) (w 0x1aea04ec09d0032 0xc622384450062 0x138c108c5650a09 0x5f423e80490062)))) (q (q (q (w 0xc412140498712 0x12210ec4e309ca 0x87428283c70abe 0xe2404e847d02fa) (w 0x34200cc019073a 0x63c1da40498c36 0x5d40e3409d85ee 0x88e1208245044a)) (q (w 0x156c3b242b1850a 0xbe62ad87c085ef 0xc2e258818d08a9 0x8fa159c4990565) (w 0xf143a1431f851a 0x1d1c1b584b4868b 0x12ac379434788f6 0x82c0fc819d0102))) (q (q (w 0x1d1a1c1c1ad0362 0xe0c0c581970fca 0x23f40894383835a 0xe0a1dac04d00ba) (w 0x18fc436857b02da 0x1f9c2f485d3068e 0x1ce41bb88ed0bc6 0x6434d83b50272)) (q (w 0xd1c21389a2868f 0xd1447685e90c42 0x23d43a283770d36 0x6043a343458032) (w 0x259432f418188f6 0x198c4a783ea868f 0x5b40fe43838e8e 0x7f61bb845d10de)))))) (q (q (q (q (q (w 0x6040fe82130e8d 0xddc3a6873901ba 0x84c1c141818032 0x3743a18181009a) (w 0x1d1447a8739068a 0x249c1bb80190e9a 0xe741c4834501ea 0x1d3a0c0c0190e9a)) (q (w 0xf143a180891196 0x11f43a687390d36 0x11820fec0190302 0x197c17e81950986) (w 0x82c037421389ee 0x7242ca867b00df 0x17c441588a70d7a 0x159445b874707d6))) (q (q (w 0x21fc3a7885f0db6 0x6043a686f906ee 0x6439c81fd01ba 0xe240fe80f5078e) (w 0x255c1c54181873a 0xd16156802a83fb 0x2d441443838db6 0xddc3a288f50852)) (q (w 0x33a05ac6630e8e 0x2c256825909a6 0x2d443f874f01ba 0x1f7c2e9862d0cd6) (w 0x36c2f885f5118a 0x198c1e2869b01ba 0xddc2af88b70e8e 0x2e00c81810e72)))) (q (q (q (w 0x17c205ac561116d 0x33e1bb87cd0e66 0xfdc06780b50e8d 0x1d1400587430302) (w 0x1ccc2e740cf8032 0x22dc331836b065e 0xddc067874f0aaa 0x1d1400587430302)) (q (w 0x181c01d40cf8032 0x2d433140db8fce 0x1d3c06d874f125a 0x604067847d0812) (w 0x2e00c800b0e86 0x1af200cc39d0229 0xb9c31340cf8526 0x5f410e8504822b))) (q (q (w 0x1dcc231418188fa 0x7c44b88030876b 0x7f616d81fc8857 0x162a22ec17d0fe9) (w 0xa343c844a180a6 0xfb41fc83828963 0xafc25185488707 0x12fe42584a38a62)) (q (w 0x10ca2afc09700bd 0x173c197443381d2 0x96012897e8b17 0xb6c1b582ef0175) (w 0x7e40ce40bb86ee 0x116a0cec1b1035a 0x24a42fa80970ba6 0x6b6177837707d6))))) (q (q (q (q (w 0x17a43f385d30969 0x16f436341f98bc6 0x9dc2c6853e88b7 0x100432983190cd6) (w 0x2342f888c50806 0x12b41f581c105de 0x14fa13bc50906ee 0x21b43fe845904a2)) (q (w 0x37c383838f0bc6 0xbbc13b84030802 0x14241bb84ad0382 0x85415c80428633) (w 0x576216815c8087 0x140c48187a502fe 0x33409c82770f4e 0x3a4072864700b6))) (q (q (w 0x156c3d7885f0dca 0xe3e00585650eb2 0xe2c1e7822b0bd1 0x37c07187070632) (w 0xbbc13b84030802 0x142409c83770382 0x25d4459838a8457 0xc4c10943cf86ee)) (q (w 0xb6c3d2842d0c4e 0x13434283cf05aa 0xe74086825707b6 0x8ac3d3885f0dca) (w 0x662109c00b0f5e 0x464055813f008a 0x14b415c82b70086 0x42c0cb81af042a)))) (q (q (q (w 0x13fc28182130166 0x1b1c42f86e50e12 0x8ac3d385090b7a 0x15943ac855b0f5e) (w 0x24da021c00b071e 0x1a9a022c0a9080a 0x2c2b280ab852a 0x9e44a040438086)) (q (w 0x11606b80448167 0x2022021c0431015 0x5740ce410b8956 0x3cc3e6411982fe) (w 0x22d41c540f386d6 0xfd41f783a30e0e 0x1314489413f86ee 0x5761bb850910e2))) (q (q (w 0x53208cc47d0231 0x16c08c87b90d42 0x159c07480e50c22 0x21441bb839d07ee) (w 0x131c35940e5819a 0x156c07280e98d3a 0x184208cc00b0086 0x1b4c02d807504ce)) (q (w 0x2b4086825707b6 0x147c11a405b812e 0x1114297816d0c8a 0xea426484910932) (w 0x17a42bf87e70c7e 0x16c1c685ed0bc6 0x1a5443e842d0956 0x23e40d687b905f2)))))))) (q (q (q (q (q (q (q (w 0x16e005837706d6 0x37c03ac0e3027d 0x1d9410f836b00b6 0xfb41fb83ef0ace) (w 0x16e2ad800b073a 0x21f43fe84ab10e1 0xec07c875b0c0e 0x10541bb808911f2)) (q (w 0x18240ae8418827f 0xe342f1882b0ffa 0xb541a6414d86ee 0x18fc255838b0992) (w 0x1824306887d1056 0x3cc20c87b905f2 0x16c09f836b11f2 0x3a4021855b06ee))) (q (q (w 0x156c021800b0232 0x134c12f405b8272 0x3a60e082ef0f9a 0xe2a08cc4ad07ee) (w 0x1064304882b02c2 0xe9431880df05d6 0xdac08c80db0fae 0x87c1fb813906ee)) (q (w 0x16c40a815d8ec6 0x53202dc0430016 0x56451f414d87ee 0x2a40a6890a82c3) (w 0x2c2ad805b0ad2 0x20b420c40438086 0x14c492405b871a 0x67623e85048333)))) (q (q (q (w 0x84e3de88690b29 0x95e3d383c50d55 0x1afa12fc5a30e05 0x9543ae426784aa) (w 0xd3627b865e856f 0x1acc1c7c3c50f5d 0x9dc066822a8747 0x1e941e286a88457)) (q (w 0x3e411587a6879f 0x18ec26740f9878a 0x524105864d096e 0x38c2ca81c90632) (w 0x7042de82770d22 0x1aac42f84ad0d26 0x22dc07c86970d3a 0x142400580430272))) (q (q (w 0x52623e83ce81f3 0x52428284f50745 0x3e6481804301f2 0x23343e2413f827e) (w 0x3cc0fc83ed07f2 0x5261b5870d06ee 0x1d6c0a486950a09 0x4e400587b909ea)) (q (w 0x10c07c8903027e 0x27c03a81ac8293 0x39407981f9071a 0x1b5427a86fb06d6) (w 0xf1c0a4847d0a0a 0x2c1bb839d0712 0x3e420a81390086 0x9543ad4075827e))))) (q (q (q (q (w 0x1654037867c81cb 0x11435f86dd0392 0xddc37e875d0166 0x1d402188b704aa) (w 0x95436a40458016 0x2c02280e508fa 0x11603a89030086 0x1efa037c47d0eb5)) (q (w 0x5743d64075916e 0x11400586b1078a 0x2cc02285688167 0x2ec03a40b38016) (w 0x1c6414086d1015a 0x1ac203ac3c50f5a 0x6743db80750ad2 0x10c05987cb09ea))) (q (q (w 0x47a021c00b008a 0x1584021404587f2 0x1d628d887c8087 0x22dc059c3c50f4d) (w 0x39625680e88177 0xe2a074c8b70eb9 0x131440740f99056 0x3e42e78629065e)) (q (w 0x17e16d842900be 0x177a08fc0ad0da5 0x237413683ed0956 0xb6c07c85f10c52) (w 0x3e617784f506ee 0x13d41e2819d0f49 0x132432a8420827f 0x5761e287588293)))) (q (q (q (w 0xddc08c41ad8d3a 0x8ae45b875d03f3 0x1f3401c836304bd 0x173c2f88629060e) (w 0x10a43bc82db0e66 0x1d743ad82ef06ee 0x4e411586d508fa 0x6b602181ad116e)) (q (w 0x8641b5864f0d1d 0x181c46686d301da 0x20142f887e71056 0x1c7442d86f10ace) (w 0xddc1ce819d09ea 0x1ee438682808457 0x1c7442d86f084bf 0x9b63bc80f901c2))) (q (q (w 0x1b2437380ad0089 0x9b4386825f10b6 0x10c17781f90456 0x1a22022c1ad0016) (w 0x1b2c07682190306 0x1f9c4158607119a 0x1ba41fc83a70be2 0x114388885b0aa2)) (q (w 0x10c45b800b06ee 0x3844468996808b 0x384494418387ee 0x138425f869303f3) (w 0x203405f86a9033a 0x1aac34b800b045a 0x14b205fc043116e 0xa4c0af82c30a2a)))))) (q (q (q (q (q (w 0x21fc07c86a882bf 0x1aac0af80bf0d66 0x11445b86970d4e 0x1b9205fc043035a) (w 0x1b1c42d80ad03f2 0x2c02183c50e12 0x3e60d68045017e 0x17d4248863f0999)) (q (w 0x20141b784ad0a62 0x14b437286850a2a 0xa4c177885b02be 0x57e07682190416) (w 0x57c0fcc3c50e11 0x10c0d6804501f2 0x11402180bb017e 0x4fc1d140f9817e))) (q (q (w 0x2fc07c80bb04da 0x11602181ad008a 0x2ee2ca8563057d 0x6620a80f50031) (w 0x2fe00582550089 0x2a41bb89350749 0x1bf442d40f985de 0x2fc07c84050dba)) (q (w 0x3e602180450016 0xbbc02f806f0da9 0x3e407480a906ee 0x10c02280bf01d2) (w 0x1c5a022c0050016 0x289c3d2405f83f6 0x5a450d406f8f4e 0xf5c15f853b0022)))) (q (q (q (w 0x221a05fc8110a26 0x1ae41f2853b0796 0x11fc11c843d017e 0x141441c832b1022) (w 0xf2c1fe40bf878a 0xcac40883e5063a 0x48c05f40e98a26 0x221a05fc3c501d2)) (q (w 0x3a6289854b06b2 0x129a07cc2db0b09 0x20e405f847712c2 0xe2420484f5073a) (w 0x1b9c0e486c8817f 0x1c1a091c70d0d0e 0x19ac4e0413f858a 0x57e1fb87d7118a))) (q (q (w 0x20e415f81df0a75 0x120d6c29301da 0x24a43dd81df916e 0x15840d686cd015a) (w 0x2fa0fdc0450e2a 0x2fe3a4828d0962 0x1c540af87c703f6 0x1ab20afc0450ac2)) (q (w 0x1140af80198032 0x4340d3873082bf 0x25c05686cd01da 0x11dc08c87ba821b) (w 0x46403387b28233 0x12041bb8505021a 0x11400c8561090a 0x157a00cc15f019a))))) (q (q (q (q (w 0x4643d980f905b6 0x3e6242848106ee 0x1412086c0dd0ebd 0x643a4828d01f2) (w 0x1200cc0450ac2 0x19c3d980f9833a 0x6b436680ad0233 0x121438a848106ee)) (q (w 0x1ab405f80450ac2 0x57c00c87c7021a 0x6602285610e2a 0x121424083770231) (w 0xf1435680a90ac2 0x2941ee8144817f 0x604398410d812e 0xe2408680670f66))) (q (q (w 0x1584242848106ee 0x19e3d483c50d5a 0x1ea403380bf0e91 0x151200cc0450032) (w 0x19941d3845504a2 0x2102033c5f10c52 0x149c3a4828d0aa6 0xddc1fb80671056)) (q (w 0x1f1c2428483090e 0x1d7c27b87bb09ea 0x149c314825880cf 0x1214241848706ee) (w 0x10141508918817f 0x1ab406e889f0dd6 0x1fd429881e5078a 0x1ea405f8749051a)))) (q (q (q (w 0x1f1c3dd875f00ce 0x6427084f509ee 0x1c5424384830ac2 0x11b44834019808a) (w 0x11d400c40458032 0x154406d87d680cf 0x1c441fb872f10b6 0x11cc2b084f70df6)) (q (w 0x95a05fc0450032 0x13dc00c80bf08e6 0x5f439740bf808a 0x9543a3828d047e) (w 0x1ec427b875d09ca 0x2fc033847309ee 0x106200cc019008a 0x14b40d7404586c2))) (q (q (w 0x182420c406790d6 0x21b43fe83d8817f 0x43612a86fc81b7 0x224a08cc17d0855) (w 0x130449541458956 0x12b443e875c82bf 0x3a40af41a78956 0x24c1e8838682bf)) (q (w 0x1c4103846a8127 0x11d42c3407180e6 0x6b6164867880e7 0xac20fdc285055d) (w 0x2794111422b8f3e 0x8e624082b28447 0x272051c4810145 0x804038409d81c6))))))) (q (q (q (q (q (q (w 0x38e056839080e3 0x3920e0c4730381 0x11d423440e588e6 0x95e4dc86748403) (w 0xe6c22081e51451 0x904275853509e2 0xa64062824507c2 0x14c40b182c284bf)) (q (w 0x9b631b84ba82c7 0x9de34b80a50d71 0x10b423b84bd1409 0xa1e1438222850b) (w 0xb0a14cc88f0841 0x1d4a02fc2bf00be 0x11943f387fd0956 0xd2c21082e90c0e))) (q (q (w 0x2d400242af87ee 0x10b40bf82628563 0xdf403985da8567 0xe92162c3a70cee) (w 0x24ba163c2c70592 0x22dc39b42c981ba 0x5ac1a686f48633 0x104a195c00d02ce)) (q (w 0x1a221b0c313062e 0x136431e436386da 0x5d411f436d86ea 0x38406e8692870f) (w 0xe8e12a86b28723 0x86434743cb8eca 0xa344f2805e87a3 0x6dc275876687af)))) (q (q (q (w 0xf7c1cb82870482 0xc7a1ebc28d07ae 0x123218fc16502d2 0xa3422e43d98956) (w 0x17041be808687bb 0xa8a043c3eb01a6 0x1aaa151c4ab07da 0x19ba1bec6cb02aa)) (q (w 0x33a1f2c69102ae 0x135407240cf851a 0x279437c40e58382 0x12bc17a880e8383) (w 0x104e10c81a887fb 0x1072162c2eb0589 0x120c26440df81be 0xc141d5441d8902))) (q (q (w 0xc161b387030842 0x1b4c3a780c510a5 0x1aaa1b3c6f10e3a 0xda4264442b8562) (w 0xc7e18f86f886d3 0x274221ec0c70c69 0x34c047444180a2 0x94422c408f85de)) (q (w 0xaea128c86d011a 0xb141d544558432 0x1f9c436808e858b 0x13c0288607011f) (w 0x144414e854088bb 0x11d416d861c88d3 0x11fe1b5841c88d7 0xb6c0e288611375))))) (q (q (q (q (w 0x38e16d80e2890b 0x182243c27911c1 0x6340124061865a 0x179c2304025853e) (w 0x1014520432d88c6 0x7fe0ff864088c7 0x12360b4816b09e5 0x12c639f80190e81)) (q (w 0x6bc0d4843f0311 0x10fe02986808313 0x1c0225ac2db1375 0x1225bc7050032) (w 0x11cc3a844bb8352 0x10b423b8460897b 0xa0c08e44bf89ee 0x25dc13142838a2a))) (q (q (w 0x9fc4214263830a 0x130600287bd0512 0x13163ab80190ea9 0x111a263c3f701c9) (w 0x142c11c44cd88ee 0xbbc0d044e58a1a 0x2344c083aa8343 0x194415f408d8fce)) (q (w 0x147e01488a489e3 0x1c12297c4070445 0xeec25b45358032 0x8ac37c44b78782) (w 0x6f404b82770152 0x11ec2fd427781ea 0x151623e85fa8a83 0x6f40b38075123d)))) (q (q (q (w 0x13d42aa815e80eb 0x1c00885fa82bf 0xe042464551801a 0x5a41f343818a26) (w 0xbb4183416982ca 0x13ec1c043078686 0x5a60b486f88687 0x11621c0c09f091d)) (q (w 0x6d21f3c18f05e6 0x1a5a0dac59b0442 0x4430a8221877e 0x1c2222cc007001a) (w 0xf0c34b448d898e 0x1a5c1e2848c891f 0x44c0ce870c891b 0x11cc1b584f50ab6))) (q (q (w 0x1234384804d0c22 0x70c0b383c500ce 0x4400680070d2e 0x1a41b581f88227) (w 0x17f4214849305b6 0xbbc089846d08fa 0x1a5c00680070022 0x11642a880190e32)) (q (w 0x17f2089c48f0e02 0x21b42e041c3849e 0x11661e2869683f3 0x12a40b5816506a5) (w 0xe741954353888a 0x192c02684128657 0xbbc0ac830d0dea 0x108419586190226)))))) (q (q (q (q (q (w 0x59400680070022 0x17d42e9836b02ce 0x104e23a87e70c0e 0xbbc246c32b0e21) (w 0xbf2209c4130756 0x3403a891f050a 0x8640fb407582ce 0x6840ac864b0dea)) (q (w 0x4403a86190226 0x59c0b2800d000e 0x1d6209870d073a 0x5ac0b281b906a5) (w 0x2fe23580be850b 0x1d406e81130919 0x151414240758f6a 0x14ac249870d050b))) (q (q (w 0x9c420c86090fda 0x4418f81c10e32 0x7061b5800d000e 0x3400380110509) (w 0x15840ce86f4863f 0x2fa1a9c4f9063e 0x27d420c40bf86d6 0x88408681c08827)) (q (w 0x1c00880750c2a 0x9c415f4075801a 0x132431d87ed1286 0x153c01584ab0a0e) (w 0x1c7436b855b055a 0xee438283f707f2 0x11d403a83ed06d6 0x1c00885fd0926)))) (q (q (q (w 0x832086c719001a 0x7cc26441c18b6a 0x43618f810c8443 0xcac36b82ad02bd) (w 0x6f41a1870507f2 0xc7e14e89c682bf 0x1c741fb83b90c29 0x1c008810d02be)) (q (w 0x2192086c075001a 0xb0c10c864b02b2 0x1ae414986f504ee 0x15841df86350ab2) (w 0x185438085fd05b6 0x57e0068011000e 0xcbc255895b0e21 0x14242e78809141e))) (q (q (w 0x57c38c846b0926 0x59c1fb861509f2 0x11d403a836b02d6 0x3400380110bfa) (w 0x1bd203ac10d0e02 0xc3c105804d0352 0x124c2e7863b09a2 0xdac0b3816508d6)) (q (w 0x43438082db08ea 0x9de12a863482bf 0x340038011077e 0x129c49c86490a6a) (w 0x1d438e815f0e32 0x17f43da81bd0372 0x1c0400680070022 0x18fc08b4075821a))))) (q (q (q (q (w 0x6e614f823882bf 0x6f616b84990fb1 0xd4c38280190509 0x1c0400680070022) (w 0x83203ac075021a 0x95430b410d82b2 0x1d41e087088657 0x2a42428618865f)) (q (w 0xe741bb800b069a 0x1c38a816b02ce 0x18520b3c011001a 0x124c23a81670776) (w 0xcbc38084b70e32 0x3400380750e12 0x1c2437a84590022 0x1c00885fd00ea))) (q (q (w 0x12dc3844167801a 0x1c0b3828500ea 0x132a003c011001a 0x11bc2568509100e) (w 0x1514313400d8926 0x1d617f84348023 0x12ac30c847b08c1 0xb3c169854310ba)) (q (w 0xffc37f4167800e 0xc841db80e7077a 0xb4418a831b059e 0x80c26140e7873a) (w 0x15040b5c46708c2 0x13e416982cf0a72 0x1982142c0070636 0x17f4300805305b6)))) (q (q (q (w 0x14140ce83b908da 0x824325815906e2 0x18d430b82a10dbe 0xeec37f84f9077e) (w 0x1c19083150636 0x15ec2fe42ff8bf6 0x140c1dc86270c02 0x158430282cd05a6)) (q (w 0x1722197c007062a 0x17f41b5834388e6 0x158430285030c4e 0xa1430c82cd05a6) (w 0xc5418d83bb0dfe 0xa1617f80070642 0x67423e85610c4d 0xa14195864885ff))) (q (q (w 0x17ea142c3bf0c6a 0x106430387fd02ce 0x1bfc1b584f9050a 0xc8418a831b0776) (w 0x9fc0f14167800e 0xcbc15f4285851a 0x1c19081e304d2 0xafc13582c284d3)) (q (w 0x9a42b085150657 0x13cc142823f02da 0xc8427c82d105a6 0x128c0b14269800e) (w 0x4ca142c0070ac2 0xafc2a4813b03ba 0xd0c2fe41338b2a 0xb4c0b586270c32))))))))) (q (q (q (q (q (q (q (q (w 0xc5418d82cf059a 0x4ee3028539000e 0x14c052893d0c25 0x192c00a815902c2) (w 0x4ec28182090266 0x1804066828507c6 0xc5418d86ff06d6 0x70a099c0070642)) (q (w 0x5425481550892 0xa2c14482370c0a 0x13ac0998271051a 0x18d412a864904d2) (w 0xedc07386df0772 0x1bfc0b383ed07fe 0xb4c27c86170776 0xc6c16882cf059a))) (q (q (w 0x14e400383150642 0xb4c17f85fa802b 0x13ec0038315059a 0x108a073c0150c22) (w 0x18243ba8133820e 0xdac235813b8b9e 0x1e20b3c2db08ea 0x18144ca86df029e)) (q (w 0x5430882db02ce 0x11d41b583bf0c6a 0xee430080e70bfa 0xc8418d83bb0dfe) (w 0xafa03cc007062a 0x70e16080e783b6 0x153a0ccc0a50331 0x156c0b541c38386)))) (q (q (q (w 0x7d42fd41db919e 0x11cc23a86190792 0xc5418d82cd0642 0x11ec0ed41dd800e) (w 0xc6c16782d309ee 0x21b404341db800e 0x1c48440878fce 0x131c1e086fe846f)) (q (w 0x76c30c82370c22 0x8b4217800b0c02 0xc6c03c89c903ba 0x76e0038321062a) (w 0x124424982490791 0x8de0ed85fa83bb 0x272406e83c50bad 0xc5418d86ff00f2))) (q (q (w 0x9a630b80070642 0x6416682d30021 0xc5418d80791392 0x932008c0070642) (w 0x442fe82db0852 0xbbc239826906d6 0x1e44e480190c0a 0x1c19083150636)) (q (w 0xdac235858a849b 0x10ec119891484d3 0x20ac3ef87ed038a 0x82c42b423385b6) (w 0x38425586df0996 0x11ec30b846102d6 0x8cc31d85fb0086 0xb3c21782d308ea))))) (q (q (q (q (w 0x13dc1bb82370c92 0x1814126861903ba 0xc5403c89c90032 0x1c19082cd0636) (w 0xf2423b862683bb 0xb4c126861903ba 0x1e44e48019059a 0x1c19083150636)) (q (w 0x93602188b683bb 0x17c41f586190bf6 0x17f423a84930466 0xddc30281dd0022) (w 0x1e44e4842f0032 0x1c19083150636 0x9da008c2370c92 0x8dc32486170786))) (q (q (w 0x962008c0110c02 0x13541d44079895a 0xe2c45984bc83bb 0x134c0fe423386ee) (w 0x8de29081fd89aa 0x20f208cc47d0231 0x15f411a84d709ba 0x9661e18794846b)) (q (w 0x424220856d0609 0x1f1c2c785d50c1e 0x37417784710f06 0x21a13bc0d302aa) (w 0x188c21c82d905be 0x1e0c3e387e704ee 0x1e8c06e84710852 0xa1610087ca84ef)))) (q (q (q (w 0x1ee438e850307ae 0xb361e087af02aa 0x71c2b382a508a9 0x62c0c98699080e) (w 0x1a3c10c82cd035e 0x1624084804d00a6 0x1ee438e803504ee 0x5541dc87a301ba)) (q (w 0xa1213bc3c10f5e 0x1acc0aa87b9051a 0x89c12083c10f5e 0x1acc13b86110172) (w 0x1f7c249843684ef 0x1f2c1b387e30be2 0x1d3c13b86d304be 0x11c421483c10f5e))) (q (q (w 0x1e8c35982ef0f72 0xb6404342778772 0x12241b384390142 0x1f7c3f3886d0fc6) (w 0x41418685cf0b9a 0x1ebc3c187c706d6 0x1ee423884290782 0xee43d180dd05de)) (q (w 0x21e3ca86b304ee 0x23e028804f011d 0x2052043c0870ec9 0x5541b341058402) (w 0x41445b4277829e 0x15443a41058f5e 0x1ee40b68104850b 0x1f0413b83c102fa)))))) (q (q (q (q (q (w 0x5d41e087af010e 0x1e540b6817d02f6 0x1cdc12c86b30e9e 0x2141a8807a810f) (w 0xfd41ae834a820b 0xb040f0854884b3 0x11520f0c6af0432 0x1ec2a4806d0ca2)) (q (w 0x864013802d02ee 0x21c1e183ca804f 0x2094311402d8f2a 0x1ee1e6812080db) (w 0x21e13d849b0a55 0x12fa0bbc42d0999 0xb3621686fb06ae 0x21ea167c3f713b1))) (q (q (w 0x5ac26180830082 0xb4e1ac84f70a8e 0x36006897d0e15 0x9c414d82a90a45) (w 0x3410582c30582 0x12d2006c5090926 0x3f2154c6590c3e 0x2c39f41fd83fa)) (q (w 0x1be42ab871e85ff 0x1b425a43058e9a 0x1d1a036c46f06d6 0xc143a782b1098e) (w 0xee43a043158e9a 0x260c036431b862a 0x1b6c1ff814f0b4a 0x156435e80cf0176)))) (q (q (q (w 0x1a6c3a288f506d6 0x1cfc2b083bf033a 0x1d3c3a686f90636 0xc543a084f9060a) (w 0x1d1c05a874c80db 0x1d0a036c71f00da 0x12c205dc06d0776 0x1d0c3a680bb0782)) (q (w 0x11cc005406d80da 0xedc27688c08177 0xf0417f8740819f 0x203a17fc7490776) (w 0x1964436861f00ea 0x1d1a03ac4290ca6 0xc562398305916e 0xbfe002856505fe))) (q (q (w 0x1a6c1ba80eb076d 0x9a40b380fd05d2 0x86445c40eb8926 0x6b401e825281fb) (w 0x46c29f416789ba 0x163413e816704b6 0x2942ec849b0b8a 0x4240de85210a4a)) (q (w 0x164441587ed0ffa 0x184c30486070b7e 0x19ec029816102b2 0x1ce400b817f01fa) (w 0x33407780f10022 0xfc428487490e76 0x1b6c1fb874107f6 0x147a00bc74507fe))))) (q (q (q (q (w 0x5fc2228447066e 0x16344fc85e281e3 0x124424c849b019e 0x1d1c33f8473141e) (w 0x3c400a84fd019f 0xdd427683850e72 0x1cec1748017076e 0xdac284851d0e92)) (q (w 0x1b41fd83f107da 0x1d1423e83bf0d36 0x561fb874109f2 0xb4427e80cf0e71) (w 0x13b41c283af075a 0x1be43a4873b06ea 0x3bc06540178a12 0x1af40488143025e))) (q (q (w 0x15242ac83350672 0x110c0bc82d505ce 0x14e428e86f9088a 0x11f400b83bf0d36) (w 0xffc36d84f90e7e 0xfc41fd83f70e82 0xbfc3a1836b07da 0x3bc0a140cb80da)) (q (w 0x152401a8091065e 0xb740b681e5035a 0xe4c479838d05ae 0x108c0aa81030d7a) (w 0x196432e88330c1e 0x1d2406584910a42 0x67429c851d0df2 0x11f400b83bf0d36)))) (q (q (q (w 0x1cfc28480eb0e8a 0x1d041ff86db09f2 0xfb41f883fb07ee 0x1b417f874306d6) (w 0x183c099830c802f 0x11cc229862f0baa 0x109c21687470cfe 0x3c400b40cb86d6)) (q (w 0xefc34d80150196 0x1cfc075874508fa 0xfb403685090a3a 0x1d0427c83ff0db6) (w 0xee417f874307ee 0xbfc3a183f70e82 0x5e24987f0802b 0x23fa065c3bf0d35))) (q (q (w 0x22ea067c509113a 0x10643a286070ffa 0xdac0368509017e 0x160445d874481d7) (w 0x182430387ed0ffa 0x1d0403685090076 0x54075873f0772 0x225a00ac2ff0e86)) (q (w 0x167402685b1021a 0x72c0b8820b0352 0x26f40c582df02da 0x115c034843709a2) (w 0x10a432186230c5e 0x1a6c33187470b8e 0xee41e18741116e 0xc5424980bf0e7e))))))) (q (q (q (q (q (q (w 0x1d1417f874306d6 0x1b427a855b033a 0xc3c083841a817f 0x1d12075c5cf0c12) (w 0x156c0ce806d08d6 0x1d14238813b09ea 0x67447a82ff0e86 0x1d0406584f50ab6)) (q (w 0x1d1423887490016 0x32e27a855b033a 0x146436d852d10ad 0xee43a0838307f2) (w 0xc12077c55b0df2 0x2fc077873f0196 0xdac2ad82ff0e86 0xbfc3a180150e9e))) (q (q (w 0x11bc4dd40158e3e 0x22ac20c40bf8926 0x3be23588d28197 0x274a07ec2a9046d) (w 0x24c048410389b2 0x144027856c8123 0x41e3be84ce8127 0x4261ff814f0841)) (q (w 0x11201ec03d0321 0xddc0ec404587f6 0x46e1508308821b 0x2262097c51707e5) (w 0x144c2a68261040a 0x24e04985da8267 0x130a09dc509090d 0x12940e24143840a)))) (q (q (q (w 0x1f7c41582db0926 0xe9426c803882c3 0xe643687e70756 0x2de05b80c30021) (w 0x30e35180190d49 0x59e28d81bf03c5 0xb320b8c0b90879 0x1c29d417f88ee)) (q (w 0x6a623c82b28323 0x5fa030c1d700c1 0x3040b8417f889a 0x72e116800a82e3) (w 0x98a0ebc289070d 0xa94141425b818e 0x7860b281e084c3 0x96203cc47300f1))) (q (q (w 0x11c403a425985d6 0x98e16382c480eb 0x29e2ec80a70b55 0xbc2004c0090021) (w 0x9a621681f502fa 0xe9a08dc3ff0235 0x27f433380f71116 0x3de1fb84ad11fe)) (q (w 0x9f61bb882107d5 0x2a0e2c3770389 0x239c3e184730ad2 0xf143588735082a) (w 0xeec1e087a10f26 0xa960ac868c8507 0xce0d788770065 0x81417e80471111))))) (q (q (q (q (w 0x11e28d835500e2 0x16ec18980030229 0x1efa001c42d02d6 0x1f0c1264071898e) (w 0x264411942058e6a 0x131c3e584f5033a 0x1cd43e1804306d6 0x1efa126c2830f5a)) (q (w 0x1eda102c24d040a 0x11cc23a87bf144e 0x2374180838a8553 0x1824303882b0fce) (w 0x20541fb84210567 0xaa414187ad06ee 0xa0c3d6836b040a 0x26441b584bc840b))) (q (q (w 0x1eb423d847d0f7e 0x2052154c7350506 0xaa40d881e10076 0x174c304805d0432) (w 0x17a441586ef0d1a 0xddc466814b02ae 0x1eb439a86b1040a 0xa143df41e18506)) (q (w 0x9c021860508e6 0x1c643e181c90efe 0x60a013c7350432 0x1d8c3df87b7027a) (w 0x10c40a847308ea 0xa0c3d683770f86 0x7fc058413d8e6a 0x6c401386ef027a)))) (q (q (q (w 0x1cd438c8219035e 0x10cc1ad8140804f 0xb4c023816b0122 0x13dc43e842d01e2) (w 0x11cc23a87bf0f6e 0x1f0c10980430ab6 0x1eb41c4839d0e32 0x9a048c7350506)) (q (w 0x1bbc0a8868d00ba 0xa0c3d687350122 0x1b44102822d0d62 0x9343df402783c2) (w 0x1cd4013846d08f6 0x3c413440278ad2 0x1efc3db805d885a 0xe24236847308ea))) (q (q (w 0x1cd4013800b00da 0xefc3d040278f86 0x1b61e18793004e 0xe341bc837b027d) (w 0x27cc4a340918726 0xcf4096413d8926 0x182426a88a88283 0xddc15984188307)) (q (w 0xd7417688fa835f 0x78606b8a368393 0xc3a0ffc36b021d 0xc74097420580a2) (w 0x8ee146823a825f 0x52126c4070029 0x213c4e242a9851a 0x65438c84070a5e)))))) (q (q (q (q (q (w 0x1f9c13142b3832e 0x104412242c58fbe 0xd2405342c792e2 0x1632053c7d30a7e) (w 0x23fa07dc7dd01f6 0x13540d942cd8bee 0xfe43aa857901c2 0x22b20d9c6e10d86)) (q (w 0x20ac13c88cd09aa 0x1e4a168c4230c12 0x4ba169c7a1004e 0xfec2c6412f881a) (w 0x289426a81ba85d7 0x1e0412242f187ee 0xa3614689b71032 0x62217ec06d0d61))) (q (q (w 0x5ac03580830082 0x189c3ac83130102 0x79401785650ab6 0x9240bb842d144e) (w 0xe6427b822d0eb6 0x5f400a87f90eaa 0xbe3ab847b012e 0x5dc1cc87f90ea9)) (q (w 0x1c9c332882b005e 0x1d643b28509034e 0x15842b2855b0ec6 0x10c45138757012e) (w 0x1ae2ad84c2805f 0xd3c261835b05c9 0x11dc48e4083836e 0x289c2b287588313)))) (q (q (q (w 0x6de23b8268834f 0x1042b783bf0a01 0x6541748067009a 0x156c035816b037e) (w 0xc4c16a836b09ee 0x69c04081b705ce 0x6243aa8a2701e2 0x1d5a020c477085a)) (q (w 0xfdc10386dd110a 0x5ac0a183ed07fe 0x124418987f100d6 0x1d9412486270a12) (w 0x289c1b5855b0082 0x2040c4876309ee 0x10623b842d034e 0x1941a682030ca1))) (q (q (w 0x1afc10c82850106 0x424491867d0dba 0xdac335860f08be 0x1d94017887107ee) (w 0x1bf427b819d0ab6 0x20425581890ec6 0x6a423b842d034e 0xee43ab83c30d3a)) (q (w 0x22cc1c9402f8082 0xbe01787208083 0x1e5a032c2830f59 0x56c0d840678032) (w 0x25bc0b685cf0416 0xdac2bd82db08d6 0x124c1dc875508ea 0x1d5c1fb88468103))))) (q (q (q (q (w 0x24143b285090102 0xbc3ad849308f6 0x8da040c7590ec6 0x11d40fe408391e2) (w 0x6261bb815b8926 0x69e28483f70fe1 0x1afa040c0b50101 0x86428786030162)) (q (w 0x10d433e816d09a6 0x173c310808b106a 0x124c0e281610bd2 0x2c02180270a02) (w 0x11d416d83770396 0x1d5434e8757098a 0x2041e083c50776 0x1d6c3af847b000e))) (q (q (w 0xd1436e402f805e 0xfb41fb83f90eca 0xbe01780048103 0x20e24980830435) (w 0x8dc0ad82db0205 0x1ee2058c6a90926 0x1f1c0e5847500ba 0x1e8c23d80190712)) (q (w 0x6a61e283ca82c3 0x454189804702d5 0x5fc2b381b781e2 0xdac3dc81af085a) (w 0x1ebc45b804302b6 0x13dc0b080150352 0x9c1bb83890f8e 0x1cdc23d87a30032)))) (q (q (q (w 0x5841df83ca82c3 0x6a61dd816082ff 0x25c20d7c3bf02c1 0x76c2bd84fd02da) (w 0x4643e888c70f72 0x5841c488150516 0x13dc0bf80150a0a 0x172a08cc73708f6)) (q (w 0x9a40fa82b50052 0x11dc21684f70a0a 0x5841c487370053 0x86a0b0c17f002a) (w 0x5540b087b9105e 0x6bc35981190da6 0x6c208cc1a90f5e 0x586026805307a2))) (q (q (w 0x1e541e183a3005d 0x83c0d5417f8232 0x5429781a9832a 0x1cdc23d839902fe) (w 0x4643ca802d0e3a 0x1f7c3f6852882ff 0x3144f541af8926 0xee43ca41c5802a)) (q (w 0x49412241cb8232 0x93c46f82710c26 0x58412a801504ee 0x1acc06e8737102a) (w 0xf041e185030f5e 0x1ee418c81cb0f46 0x1e54016817f02ee 0xb1a08cc02f0232)))))))) (q (q (q (q (q (q (w 0x11140bb82e30b06 0xb1431c4125885a 0x5f409241618c76 0x5fe4828118824b) (w 0x46202ec47b00b9 0x181a0d3c36b034e 0x1aa420c887d028a 0x14241fb81a70926)) (q (w 0xea0a2c36b0232 0x5a01dc66b0c1e 0x24140a2401786d6 0xf0435383b90d4a) (w 0x51615886b10d46 0x13dc21681b710f9 0x3fc3c541a788f6 0x1e1c4828119034e))) (q (q (w 0x1e4c35183c50f12 0x3fc3c941b7816a 0x4641e28789016a 0x72e34f891e81ff) (w 0x72c07fc0ff0f15 0x16fc44582530316 0x384150866d0cce 0xfdc0db86e10faa)) (q (w 0x1e4c3c389050232 0x1a8c1e28789016a 0x6de0178015043e 0x65410784250c01) (w 0xa2c11588c70fa2 0x11ec1df81b7017a 0x1740cd41b78d46 0xf143c480b50f26)))) (q (q (q (w 0x12ac43e80fe8337 0x17e432987fd10e2 0x241408c819b002a 0x1e4c0db86c30f0e) (w 0x1a8c1e28789016a 0x51207fc6a3077e 0x46207fc0ff0786 0x3fc01789050112)) (q (w 0x1c4c23a8102828b 0x40e0ad82db0926 0x22fc37181a70f32 0x1054017811906d6) (w 0x24141c480b505a6 0xe2405a82d3028a 0xf143cb414581fe 0x844353419b8d4a))) (q (q (w 0xf3a0d3c47b09ee 0x6de08c80ff1186 0x1b940b580470769 0x3c408a885f0626) (w 0x69c1e281b7085a 0xb4c01784f70232 0x66c07f8389016a 0x11e482847b028a)) (q (w 0x2c20a2c4750915 0x1ac407f86a908ea 0x81c0a340b1816a 0x50c34983b30762) (w 0xc4c45f816b00d6 0x3c448281150232 0x2c4216819d10fa 0x11ec01784f706d6))))) (q (q (q (q (w 0x3fc1dd86a70712 0xefc02380b50d62 0x200c3894047808e 0x11e023800480d7) (w 0xf141df80670f11 0x74435b40678786 0x10d426c815a8163 0x1bb207fc6590c3e)) (q (w 0x5da0a1c70f0e96 0x90400a4147867e 0x5ae249871a82b7 0x27fa099c5550265) (w 0x3c004417781ba 0x3fc38940098026 0x6fc196400f8926 0xc5c080816703c6))) (q (q (w 0x10b40088115044e 0x51a009c4f70006 0x79a07fc477085a 0x2dc008822b02f6) (w 0x1caa025c0950096 0x49400a410188f6 0x2e40cb8010824b 0x1c2978873018e)) (q (w 0x6a42038971028f 0x1ac21b4167800e 0x124c23a8147084e 0x10dc2138346828f) (w 0xcc38986590c3e 0x51c0df8195041e 0x11d4249816702da 0x46439581250f4a)))) (q (q (q (w 0x1414465891d1016 0xe7400a84f70202 0x11c07a839d078e 0x202c0078118828f) (w 0x13dc08085051196 0x11d41dc878905b6 0x912007c1470f2e 0xc407f84450b06)) (q (w 0xeb417d8013030a 0xa42b0855b0006 0x1e94037842d08ee 0x51c3cb83b9001e) (w 0xe00a84f7089a 0xe001856503bd 0x1a02007c1030ddd 0x56437086c30096))) (q (q (w 0x1c4a009c14f02aa 0x1e4c1b5801311aa 0x40c08c40138f16 0xdac2ac4029920a) (w 0x11c16d80290da2 0x3ea014c0b50006 0xe341bc80a705d6 0x9ec13a882b0ffa)) (q (w 0x22b416b86090c0e 0x55405285590846 0x1edc364836b0a12 0xbc09c80290f66) (w 0x3d41e3805d0026 0x2d44828119082a 0x11c00a800308f6 0xaec4b1852c8053)))))) (q (q (q (q (q (w 0x16dc373404b8a92 0xdac08d406f8f6e 0x12c037800f029e 0x13bc23281d70956) (w 0x65c27e82fb09ce 0xa2c46387d10022 0xf1c02e80130052 0xc20a804701ea)) (q (w 0x46405a847b000e 0x3e0178015120a 0x83c27789650065 0x14bc1208011037e) (w 0x1c14580c5118e 0x11ec482816702f6 0x554100401389ee 0x1e640b680130d8a))) (q (q (w 0xee409281670f42 0x11ec48280b5001e 0xc02384f7000a 0xfdc00b400f802a) (w 0x3c0bf85090006 0xdac0aa82ae802f 0x1fc2014c2b30da2 0xbc414f829d0472)) (q (w 0xdac0aa80d904b2 0xa428480170d92 0x5fc092801307ee 0x5409c847b016a) (w 0xe741e3802f01ba 0x105402380f5001e 0x1fc2001c0050006 0x20a007c3ef0a16)))) (q (q (q (w 0x6e429f401388ea 0x4e432e866b0a42 0x1ff4433831f0a12 0x95400140178bc6) (w 0x6b2001c047005e 0xf7c004402980e6 0x1ffc4d3400987aa 0x3c408a402f84de)) (q (w 0x11e2b2800c8067 0x14241bb80f70299 0x17614580148097 0xab42ad80e710ad) (w 0x1ce256811a80df 0x20e26c85c10121 0x52053c4d513f9 0xbbc01c40b58e7a))) (q (q (w 0x31606280148073 0x52049c0d30125 0x89c00a40bd817a 0x3c60ba801481cf) (w 0x5207bc5ef0029 0x90c00a40fb847e 0x40613f801481ff 0x5208cc2890029)) (q (w 0x91400a40c18182 0x2e605c80148237 0x52063c0c70029 0x89400a412582f6) (w 0x5360be8014828f 0x520b3c1850029 0xa5c00a4175847a 0x5f6376801482f7))))) (q (q (q (q (w 0x520bfc9710029 0x1e1400a4095812a 0x65640c8014830b 0x520cbc9bf0029) (w 0x82400a419b93de 0x6a60f88014834f 0x520dbc8550029 0x1fd400a41b98596)) (q (w 0x4d609a8014837f 0x520e5c22d1019 0x231c00a41d183f6 0x76e3b0801483af) (w 0x52098c1310029 0x60400a41df843a 0x78e12f80148303 0x520f2c2230029))) (q (q (w 0xa1c00a41e787ba 0x7d612d801483e3 0x520fdc4c10029 0x213c00a41fd9076) (w 0x5c60b880148403 0x5205bc0b70029 0x189400a420393ce 0x82611d8014840f)) (q (w 0x52108c2c70029 0xa3400a421d909a 0x5160a280148447 0x520a1c1430029) (w 0xc3c6401582d6 0x5ac00c879a82d7 0x14640a384f2844b 0x1d8c03580be844f)))) (q (q (q (w 0x612035c7650eb6 0x8c3f541e783ce 0x1fb43b481af135e 0xfe434c41af8926) (w 0x64013422b81c2 0x8de20280e4845b 0x38e239842901c5 0x3f6239849301f9)) (q (w 0x23b40e482f30051 0x1f6a014c2db1202 0x188405f41c98c42 0x1e6c16d88eb0bd2) (w 0x245c1f3423b8006 0x5c2c680910eda 0x126c24c83f107f6 0x11cc2568a0f019e))) (q (q (w 0x6742ad87a306d6 0x25c2e8823b0f32 0x1e6c07a876b0f3a 0x1d5c1e287970006) (w 0x24411881a88477 0x18ac29283e704e2 0x1db433286670fda 0xfc41fd80170b1a)) (q (w 0x283c067849b0932 0xdac2398509095a 0x6742ad85d10f46 0x1e5c07a876b0f3a) (w 0xc3cd8757078a 0x3f42e841a98476 0xc3cd879901ea 0x1a98352)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(1,231),(2,168),(3,163),(4,139103053717710),(5,6235476935654773530676),(6,1152991331984662629),(7,4612172460519565484112),(8,9798992004),(9,563005484463005721),(10,15385251158945073766452),(11,103065612158152291971088439),(12,16979255381),(15,2150175607069896720337864199553028),(18,314473646274736963223181254703),(19,138546787311701),(20,59157542094168722112458350963619790852),(21,140204511576254),(22,139649050722388),(23,4686036001307275018300),(24,8560320698774942154901),(25,76170886956420412948971689),(28,124832438029156795909070902),(29,210565000339543),(30,32039153918684608174850087),(32,180875367579668),(33,9482387620504831451221),(34,193522570109007),(35,1013379743536177253),(36,1855542427017584676),(37,38388006922706997457100825),(43,562167574183426718256319061290772257718327),(45,3579091735399373602836),(46,12684861492),(47,1153060607593250978),(48,1207024624592855044),(50,16912449632),(51,16979796064),(52,32644834507279763107266628),(53,9372081021901787922486),(54,16912687228),(55,1148555909729108127),(56,9298194910891219886167),(57,38387195238936808475852831),(58,14056914439506230026321),(60,1612358492500017239),(61,995397782834733202),(62,1477237857079992337),(64,1125953239532625974),(65,886467830734173181430481453062),(67,208915598254109),(68,4686035998007800537143),(69,1477237856945774609),(70,68626588210679803741823939762308300822),(71,8376892688969767052951997208797193),(72,12544263398417475207174),(73,56826647010265992777517147403539652617),(74,968361341596360756),(77,15089819494548301324294),(78,31435871731117794429165575),(81,32946955232168386186657838),(83,4685968444013859725344),(85,123155503644725),(88,3969679664935341329451999059053977205815590958),(89,126454105686112),(90,103366039478324),(91,86321663098932),(92,117107988783156),(93,6235476935105017716788),(94,86321931657268),(95,1603350193733673028),(96,117108257234996),(97,1139528367697231896),(98,117108525670452),(99,117107988668468),(101,4612235510914549940284),(103,4686036001307006582864),(104,1603340847884836900),(105,1540287703248216083),(108,436899197472735254),(109,15237582619218283315238),(111,14647106643980540108804),(113,4612149944720048955421),(114,69825901346903),(115,12013690932),(116,9445881522749001294014),(117,125732122599589612026888217),(118,140754468339869),(119,563005485268770848),(120,95119098552372),(121,463924094242054226),(123,97867072217140),(124,17181884645),(125,103366039732276),(126,68726389776469),(127,97867541938228),(128,12685107252),(129,69827377799253),(130,932341889620869256),(131,13577956663116312674384),(132,12987079838375883300889),(133,8818106684264044888144),(134,3579060210200169668637),(135,1585320400517308441),(137,10939588632),(138,76170886956420412948971652),(139,61147003097275227364555517762478899266),(140,12684992564),(141,103365100077108),(142,75564874335441879278280851),(143,9371648620261259255829),(145,9445759841431925784592),(146,92919806599220),(147,684616420914790424),(151,9445881518899636953303),(152,139103321792564),(153,9408979023552426246306),(154,8412706181899091124276),(155,9445881505700933525661),(156,67),(157,38388006895683748143300637),(158,1010273924621897149609019056194),(159,32039855016569794759639046),(160,8154384221867863130260),(161,1153061703212212276),(162,1878104405485199412),(163,12550823988),(164,33249445004549917436936224),(166,125905424130100),(173,103366039601204),(174,10268442678),(175,70617752567242752958995143066976354370),(176,111527318024108413041164292),(177,9445872513899271127228),(179,125905155432500),(180,117108928356404),(181,14227914836),(184,959348643239198744),(185,1315106069726666756),(186,103914923008052),(187,963857185367072791),(189,1153060604707446836),(190,1153025969084309556),(191,124807187562548),(192,1153047412916690996),(193,194072191590460),(194,9445872512250003554356),(195,125355601207437),(196,68726255444053),(200,17114325164),(202,140204712886324),(203,103912170749980),(204,25692699076970091001331729),(205,9445687775043271245840),(206,140753999012009),(207,38388006945228844958466096),(208,3800466180030907809814),(209,102767402575407289396273172),(211,1153010575720194100),(212,9076761947504357908566),(214,32039670540121858879045636),(215,8458074321772939509301886037884957),(217,524934334982823168692584087605),(218,8377360631211311268886134110142508),(219,1153060609606778932),(220,990878240020308020),(221,4686022487209387999264),(222,1711554783766814797),(223,135802303840308),(224,1841999188716781584),(225,9445881521647878914210),(226,117108995498036),(227,102266259734690),(228,15680200893645992788004),(229,702645110458195989),(231,1657385142991847469),(232,77075441242078467832651828),(233,881501563393400308432514744324),(234,14093884496543895789647),(235,103364630306868),(236,3579060208550902226973),(237,1153061703682113588),(238,1540298698364862486),(239,9113736533434378256436),(240,3800466176178926116889),(241,139102516387892),(242,846772398799880244),(243,9445872512247319044148),(248,9334836220551800979508),(250,1044961021926613044),(251,1031421083033845924),(252,227056064151631),(253,140748361293876),(254,77380587633858429014261812),(255,193520556285977),(256,117110606028852),(257,137999716352052),(258,12101532530699741110277),(259,846766900167876660),(260,16980099124),(264,8560320691626505961524),(265,1153014424212332701),(267,69825901232195),(269,1531279404347662361),(270,103364361871412),(272,13577290084189959757871),(273,1148557008502423604),(274,1139537163924963430),(275,9408947487359112798260),(277,31133566534276586880155679),(278,8322211925),(279,954848886466486293),(281,463918596079878212),(282,4612068857384620294164),(283,69825901289503),(284,37782953658532082238308398),(291,1711436585125765173),(294,103915527094324),(295,563005485268566048),(296,1022571721747150195295640870967),(299,59152755433121046056936128967443071012),(300,436896997912608790),(302,124826092322162295106363431),(304,1139513522008613011),(305,881516675039932465394288345092),(306,140204712902846),(307,85765463965721),(309,105015844151461),(310,311994441502579288907440308268),(311,1720444885033345118),(318,3800421139085556629524),(320,1153061703682113693),(327,37782769240641938240618564),(330,123151745196057),(332,33249297399070480161701920),(337,591802740230241978953385951254),(338,9297807599672186118169),(340,16980090932),(347,126450682732569),(356,86867257270295),(358,115465624213968196417077318),(359,4686035998007800332320),(360,37782510914157413711216669),(379,17248010294),(380,141302680240230),(382,16912449560),(385,463924094242054211),(387,108210962388052657274740804),(388,38387453493361538668937248),(389,13208337187768711438383),(392,15053020595190753755202),(399,1720444884026351671),(401,13208422760010325221414),(402,15436906723),(404,13577299091389214728261),(405,140750106345637),(418,140204511576223),(432,1008928926440464542),(433,1035907085978312785),(436,13577299093589848596497),(438,881479806750249125659288428580),(446,8486204919017993150497),(448,14647097636781151133702),(455,139648245416032),(456,711652309847171095),(464,1153024871183433873),(485,139648178307125),(489,33249445004552116728627268),(492,108211479504873220928684119),(493,761195758468890759),(498,5756068777312087449624),(501,1540287703248683030),(510,13208337187768913027151),(516,17114833128),(519,77380661434351023514378446),(521,3579091735399239286804),(526,202317321011280),(530,8560081976655523029127),(533,139098422296600),(543,954842291477094409),(544,12101532542244747419653),(549,140204511707326),(554,104466222489745),(557,554644290319050844056945598517),(558,7159948112750666827515162131636233),(561,12618144951404469870623),(564,1720444882952609847),(575,202317321011297),(580,108211478896886720403791879),(590,114861087508177387602190381),(591,4686035998008270110752),(592,210474592166713568188476604433),(602,13134568226422474448981),(605,96768164659336),(606,1477237308465479748),(610,139102583947318),(611,69825901371479),(621,846773498512949407),(623,13134550210374361784388),(626,4612240021110173220910),(632,1153025969889755293),(659,15385134050509878386741),(662,102266461036706),(669,140200551743650),(676,105014904504479),(679,1153061708313116862),(683,140204712468642),(684,3579051200253008257049),(691,1144031963700273247),(692,138546787033113),(693,79171347423286),(696,38388006954236044213231703),(697,1842008532686258180),(698,9924825742699498405954),(699,1878069769795043388),(704,208915598884965),(710,2576128490155799620174094440783916),(713,208915598884941),(714,1153018272503029917),(715,3547421),(716,32644834507279762436161544),(723,14499618272979467206722),(724,1783483730447679532),(725,1819512527466643500),(726,1842030525603495980),(732,2924873),(736,196819494387791),(737,257520848090832964249144467479),(740,4686036001857165107280),(744,5772050456),(745,3481929),(746,3514697),(748,14942340130748496445506),(749,14610298737421724516418),(750,8265136760400524206236),(757,23623114846),(761,314463067140644518311135330335),(764,1711437685778194461),(775,3514721),(784,3481957),(790,3481959),(793,38387896242242555669512224),(799,3481969),(808,103915527094429),(811,16040902799),(813,38387453524886736060530736),(837,262470492037476332793191841836),(848,1144039658134085701),(855,1153024869572796561),(871,139100905914530),(874,140753058644022),(876,468427692258361352),(889,1657385142991986736),(893,16576921702),(903,1153061704957182097),(905,208915733127269),(914,1153061706769121439),(937,115465033918161135642271766),(950,1720444885033345086),(952,140204712829085),(954,1477237858892283912),(956,463926292795531286),(957,15237506058024618049574),(990,1153024870042583199),(998,1540287703718486098),(1007,3416421),(1008,574473397570256378651057537109),(1010,1612345298226176038),(1011,3383639),(1012,14093884498193163231319),(1014,3416445),(1015,3121505),(1017,38387896264764402701156432),(1019,140204713017564),(1020,186922815889428),(1021,7748766872050519959116362566647870),(1022,3383679),(1024,4686035992508430213151),(1028,4612235518062315241552),(1029,17247993952),(1033,8412399899736201928725),(1034,17248010364),(1035,13208364209916567248966),(1038,3137889),(1041,1535780805556174880),(1043,9445881521099733917855),(1045,3416405),(1049,3449173),(1051,1720444885033402430),(1055,3984965147614192730144),(1058,16576921686),(1060,3023207),(1067,140754602557599),(1068,1148541610709139598),(1069,1153060604170485919),(1070,1720444883556876350),(1071,4686035992510107934751),(1074,3579051200253008281620),(1075,3514709),(1078,3383655),(1084,15237582613719651172374),(1088,12617900199),(1089,141301472280660),(1096,3449161),(1098,3837359660480604667912),(1099,31435650401713008331194376),(1104,38388006927213894478315558),(1110,4612235510913610252320),(1118,1589840495638200382),(1119,4686035998007330529311),(1122,3514711),(1125,2089192),(1132,117653515968537),(1133,125352715067446),(1135,23623114784),(1137,116553870123033),(1141,186923755413524),(1142,186923755413586),(1147,125350030385206),(1155,16980558056),(1158,1477237858892300356),(1159,257515709270439689015296950280),(1160,4686035991410395021332),(1170,25692699076967891776733192),(1172,463918596079403028),(1176,1535784652907249672),(1184,38388006841633956014825497),(1193,14093884498192089145375),(1204,1035944471051493460),(1205,1035945576267300947),(1212,77380661420849018577494191),(1215,13208364209916567396390),(1218,38388006850642804537008153),(1220,105011816611870),(1222,130307430523052),(1224,1135032458745126981),(1225,14093884498192089202719),(1226,140204712845471),(1227,14093884489946423025695),(1237,25502392427),(1238,208915598377019),(1241,1720444884831576111),(1243,140204713017532),(1249,12101532540045589946385),(1251,1720444884026376251),(1253,31435650401713008196976648),(1254,208919893893245),(1255,15385147564608570400813),(1261,122408425186410819356295234),(1262,119688342092277903713206338),(1263,8228216247351033626654),(1264,13577366645385034596400),(1273,208915598770267),(1275,3579091735399373209620),(1283,37783433354953239218593817),(1287,4686036004056255488080),(1297,124825428261900238379860023),(1298,3579091736498884837398),(1301,572025878461530172),(1307,3800466176178926116886),(1310,4058752123909030936608),(1314,4612172460518827065376),(1315,193520556285969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c620c881d132d 0x155c3d18567095a 0x158442d836b0dc6 0x1c143ab81a90f42) (w 0xf143cb80030f36 0x1b140a5841e8353 0x19ac105860f01da 0x12b41b5885d0cb6)) (q (w 0x159c001879b08e6 0xa841e2879709ea 0x1c142b0885b0dc6 0x3b60d488450eae) (w 0x1db413885770cc9 0x110c2c687bd05aa 0x126c37183f107f6 0x202445f80cf0922))) (q (q (w 0xf0c2e88033064e 0x1e64239836b08fa 0x1dac382879d001a 0x14243ab84e301ea) (w 0xf143cb80ed0f42 0x2114001879b095a 0x1ca40d484ff0352 0x1afc13c87628067)) (q (w 0x6a619883e881db 0x5de16481770ead 0x1ac211dc14d0009 0x2e407f423d854a) (w 0x1f9c3fe875281ff 0x90610c8004847f 0x1f9c43688170749 0x90e1fa84af05ea)))) (q (q (q (w 0x9161fb84ad047d 0x1322099c4f50265 0x7b4191424986be 0xe0404841ed9366) (w 0x103c2ee813284a7 0x13e40018555025e 0x4ce1078004825f 0x19c1e083bb0185)) (q (w 0x1a92033c255082a 0x72c35140c384aa 0x4c400241cb845e 0xaa40ad406780ce) (w 0x83e092811a8263 0x17a2092c1250009 0x23ac16d84710392 0x14c44c685328393))) (q (q (w 0x96e044822c845f 0x16e1bb83f900b5 0x5e60f481790009 0x108a12fc4710969) (w 0x19c3ab426982ae 0x29e05389f684ef 0x30e3ab80330185 0xfb43fb84910291)) (q (w 0x152c13280090956 0x1e6c239851301d2 0x1b140aa836b0006 0x19c3cb83c703c6) (w 0x30c3ab84f50aaa 0x7c2074c0330d4a 0x3a415581fd072e 0x30c3ab8067078e))))) (q (q (q (q (w 0xcc38285130aaa 0x5340fb40e9800a 0xc8c051818b0f32 0x14fc4e381ed0992) (w 0x82c43687fd0c7e 0x28f41f886070c1a 0x554239830911be 0x1e5c362834106d6)) (q (w 0x1dac1e081e30012 0x1e8c25680330d4a 0x14001879b01d2 0x2401983c68013) (w 0x5360db82770536 0x132424882a90a6d 0xdac29f86690c7e 0x12b41e080090f2e))) (q (q (w 0xc3cd80e90f46 0x141423685070536 0xf1a004c14d09c2 0x26019800904ee) (w 0x8542968515045d 0xaa40f3819d057a 0x158400287050012 0x6c400240098186)) (q (w 0x53602e811a81d3 0xca0d8c0f10009 0x11f400241e3877e 0x65419d89b683cf) (w 0x13bc0ad41f18552 0x7f6089871083ef 0x81a0a6c0bd0299 0x51c135416782ce)))) (q (q (q (w 0x53407b82c3057e 0x181c0fc84e481ef 0x22b42118a4509a6 0x7e622a8004829b) (w 0x56a103c157059d 0x156c195422f89d6 0x9ae0ad81470236 0x14ec0e389790579)) (q (w 0x4b403d813484ff 0x4b6263878880f7 0xf0c09ac1e302d6 0x8b408d826b005a) (w 0x254c374428383c6 0x131c01d80030eba 0x3943d3403b83c6 0xec3728003080a))) (q (q (w 0x434369403b83c6 0x1d9401687af0de2 0x9ac08d81e30076 0x140c212403b8506) (w 0x79429680111102 0x3dc08d8165041e 0x4360ad8147043a 0x1ee08d818700f5)) (q (w 0xc5c09081410371 0x59c1e18503022a 0x8740a3810d00f6 0xec07b81f702b6) (w 0xf1401d80f70ac2 0x14b4073811c8077 0xf6c2a484db0022 0x59411780f1041e)))))) (q (q (q (q (q (w 0xee002803b0236 0x1ee28485670375 0x217c078c3c30f11 0x78c3d786e50eb2) (w 0x2c0c487b281ef 0x232c23680050302 0xec154806d03c6 0x5a4380410d8712)) (q (w 0x46429d82c0822b 0x47601d810d022a 0x404090c52d0009 0xec0868115023a) (w 0x1e541038680821b 0x9c40f183c30d86 0x3c4154806d00ba 0x152409082c0822b))) (q (q (w 0x1ebc3ac88010dca 0x40408c827103c6 0x1b41e2810d000e 0x15aa08cc03b0552) (w 0x14241fb80cb0112 0xfd406f8a24823b 0x126c3fc80210b52 0x20ac2bb850d09ca)) (q (w 0x55c30488ad148a 0x1b4c3478a4706e2 0x46408e87c70eca 0x78c09c811506ee) (w 0xaa4036805d04e2 0x9340f5810d078a 0x1bc2010c03b000e 0x28ac3b286d303b2)))) (q (q (q (w 0x4561bb839d0ace 0x1ebc3ac88010dc9 0x52c03d4115822a 0xf0c36187950336) (w 0x5f414d811501ee 0x1c0108077034e 0x17413881e3073a 0xf1401d82a900da)) (q (w 0x15c40b54021821a 0xdac065407792d2 0x9c40f1850907ee 0xee01d82a900da) (w 0x220c17c87c70175 0xf0c0f180030ab6 0x8601d80050042 0x3c4005c00b0009))) (q (q (w 0x78c00187a708e6 0x861e280210f52 0x1e5201dc1db0009 0xf14096407b898e) (w 0x2ee01080c103c6 0x2ec3ca88830075 0x3d408980210182 0x18fc23f800a8077)) (q (w 0x2ee23987f90bd2 0x11cc05d87a90015 0xf140f1803b012e 0x2243ae400b8042) (w 0x304112806d0f1a 0x1e9c0f18021073a 0xee001800b078a 0x50c1b182690d11))))) (q (q (q (q (w 0x1e9c01d82f90f82 0x1fe44158609078a 0xc0fe878d0d96 0x25c05e80c10016) (w 0x2e07a81e30042 0x141c1f683450dd1 0xdac29285eb00b6 0x20ac30482790006)) (q (w 0xddc1c688670cba 0xc059800b015a 0xee14080048043 0x3d40fe80210d96) (w 0x153a010c0030ab6 0x20436e898900de 0x18fc23f85db01be 0x4e41c689290bd2))) (q (q (w 0xddc07a800303fa 0xfe41f6855b0a72 0xaa02dc3f507de 0x4fa037c55b0386) (w 0xab44c4809d0dd6 0x16c04f806f0536 0xfbc1fa82d705ba 0x3cc11983ed07f2)) (q (w 0xc0fe847306d6 0x14e41bb800b01ea 0xfb4037405b8042 0xe342f187e70f9a) (w 0x3d400181fd015a 0x276005802106ee 0xab40ce87e50dcd 0x38404e80050496)))) (q (q (q (w 0x24a42f1886d02ba 0xddc00580ad071a 0x16c01084f50ab6 0xf1401d86c68043) (w 0x156c07a800303fa 0x9ba010c05b0042 0x10143e688c50cd6 0x16e001875d06ee)) (q (w 0x27636e82130009 0xc0fe876500b6 0x16e35f802101ea 0xc04fc4c70eb9) (w 0x1d6401087650167 0x244202dc05b0aca 0x16c056827906ee 0x16e01087650016))) (q (q (w 0x24a40218213023d 0xb742ed80df000a 0xfd42b3823305ae 0x3cc239836b07de) (w 0x3d400181fd0272 0x1f1c1bb839d0016 0x2b602d8021098e 0xc05680890f81)) (q (w 0xe3a044c05b0042 0x1fea010c0890042 0x18b43358451089e 0x17c42fa88c50a4e) (w 0x118c20282a10be6 0x2b6177821f06ee 0x1e9c10984730085 0x1b9422d87a90006))))))) (q (q (q (q (q (q (w 0x7f41e287a7015a 0x2c02d80f50006 0x1401085090112 0x8b40f1402183c6) (w 0x19c09a40218042 0x841e1806d0eaa 0xc0fe85568087 0x1b4021879501ea)) (q (w 0x10e00280210786 0x5ac0ce84f500f5 0xf143c483bf0066 0x131c441405b8042) (w 0xcc1e2878900b6 0x14010816b077e 0x841e2878880b7 0x8640ab868080db))) (q (q (w 0x6cc13c8857049e 0x131c3ca82810d86 0x3d400181fd00da 0x1e2c0058043000a) (w 0x78c010816b00b6 0xc03b81e280db 0x5ac02d878b08de 0x1b444185650f12)) (q (w 0x861e180430042 0x283a021c1551159 0xc3cd405b8932 0x1ee405f87c080db) (w 0x24444c440778f96 0xddc076892901ae 0x27203dc0a9004e 0x1b52044c5650dfa)))) (q (q (q (w 0x23dc23e866b1326 0xfac13e8005118a 0xa6c03d808901ae 0xddc001875d0aca) (w 0x13143aa80a9004e 0xeec1e0869d0eae 0xc17c4027878a 0x226114826080f7)) (q (w 0xff204ec85f0459 0x261411640ad88de 0x2f6241826c8177 0x7b2012c4b90049) (w 0x11d414740c183e6 0x37e10a80048197 0x1202cc0590009 0x64c002405580aa))) (q (q (w 0x3c60d2800481db 0x1eea002c1ab0009 0x8435540f58006 0x18bc16640f78006) (w 0x12bc124410d8cd6 0x45623988a08227 0xfc0e381b101d1 0x19c3aa403f81da)) (q (w 0x742ba806080cf 0x76094812b0222 0x12030c2410581 0x2654349403f807e) (w 0x4cc0e840e98d62 0x44615682bb01be 0x24a01dc55d0075 0xdac121830d0b26))))) (q (q (q (q (w 0x137a049c7e705de 0x53c358411985c2 0x174088411d8dde 0xb0409984f08223) (w 0x7a41998372823f 0x2160318085020a 0xc2082c0210d4d 0x2c34e403182fe)) (q (w 0x48613989ac8017 0x15602a80590021 0x82c02cc04d0975 0x1ac412786a88253) (w 0x85c3bb412b8d4e 0x4d623986aa825b 0xf606d803d0219 0xf206dc6570a9d))) (q (q (w 0x183c288849703de 0x52414c83090c0e 0x11bc25684210c66 0x43616e8204807b) (w 0xf61ff80730079 0x43209fc4fb104d 0x5e2020c2dd0082 0x1c0e3406380c6)) (q (w 0x5060038548821b 0x9320abc0070b29 0x1c328415d800e 0x59e00386ae82cb) (w 0x1c3a0b4c0070d9d 0x1c3924179800e 0x4de003813682fb 0x136a0c0c0070741)))) (q (q (q (w 0x1c02f4187800e 0x64e00381fa80bf 0x50a0cdc007034d 0x1c0974143800e) (w 0x1be003806e825f 0xea0cec00704fd 0x1c088403b800e 0x47e003811e8223)) (q (w 0xb02003c007007d 0xffc118403f8266 0x69e0a082be834b 0x55c09980df02ca) (w 0x75440e804482cb 0x4840de868a808b 0x16aa090c82b0fda 0x1ff42ec830b063e))) (q (q (w 0xfec1f8849510da 0x5bc20983d30bc6 0x7241b582db11d6 0x1a9c35484ad0852) (w 0x95435686ab0ba2 0xf2c09c81cb0006 0x5b40c5812882df 0x7244bf8775099e)) (q (w 0x21b42e9863f095a 0x21942f185e906fa 0x4a61b582db11d6 0x1d543ac875b0eca) (w 0xeec001839d02de 0x11b407c83b90396 0x5be27c85610a0a 0x1b840a7836b0079)))))) (q (q (q (q (q (w 0xf6351878d0f16 0x53c25683ff014d 0x6ae35487b10dce 0x18341fd83f102bd) (w 0x57e05382db05ae 0x55e0ab80df034d 0x6aa01ec78f0079 0x18fc08341a79026)) (q (w 0xadc47584ad0bd2 0x692083c36b0152 0x41c3558693095a 0x41c34e41ab86d6) (w 0xffc0a780a6820f 0x69c0d581068367 0x14142368157007a 0xc149856101f2))) (q (q (w 0x2ac0b783b909f2 0x904161403d8776 0x270c0abc68f020f 0x1a8447585e90ba6) (w 0xa4c23980f90f72 0x1ebc40a87950152 0x5bc01e86b30f82 0xeec1dc84f90006)) (q (w 0x9e4021403d8a3a 0x69e47186a282df 0xdf436582d10f7d 0x73c09081168357) (w 0x1ff431f80c1083a 0xfc416d82d710da 0x1824303860d07f6 0x237c0538865147a)))) (q (q (q (w 0x29e23984ad06d6 0x6ac053815504cd 0x68a08bc00306d6 0x19640f3816d1066) (w 0x17e435482350922 0x1ac40948279141e 0x6ac23981170d22 0x72c001836b025a)) (q (w 0xada08bc3b9034e 0x18c0a041218006 0x236c33e824103f2 0x9c412a86dd0922) (w 0x276c2cf8173046a 0x16c50784810936 0x5642b480fd019e 0x11cc05381b30082))) (q (q (w 0xdac0548121095a 0xbcc0c7811480c7 0x1a7400b858d04a6 0x1141f889dd0936) (w 0x1424067805b141e 0x1aac09a86b1095a 0xdac09680630d5a 0x45c00183b9034e)) (q (w 0x29e07c86a880c7 0xeec055803d00c5 0x57c432403d8796 0x6b2031c36b0846) (w 0x24c41c9411585ae 0x13e407c875a822f 0x60433e41298aaa 0x4bc1328293054e))))) (q (q (q (q (w 0x20ac02980eb07da 0x4a416d88eb022e 0x954204846d0aaa 0xeec1dc88e306d6) (w 0x3f437440eb807a 0x5f407c8123023a 0x48e27c80030ab6 0x3e43ad80ef0ec5)) (q (w 0x4a612a84f90ab6 0x53c0aa81590245 0xee401e88e30252 0x156c07c40eb81d6) (w 0x3ac05488e28247 0xb6c05340a98772 0xdac27c855510ca 0x3f409186a881d7))) (q (q (w 0x13e407581298d62 0x5e2075c0030d56 0x52c33786910526 0x155428e80e902a2) (w 0x13e407580e98252 0x29a075c0030d56 0x1f7c014855509f2 0x1ab421186091056)) (q (w 0xdac00186ab08e6 0xc35584f90252 0x174407580af01d2 0xc1ce80a90d56) (w 0x2aa014c03d09f2 0x1ec2014c0290776 0x283a01ec47308ea 0x12b4249871300ea)))) (q (q (q (w 0x1ec4081878c80eb 0x8401440a78f82 0x18e419484bc8053 0xd94317886d0baa) (w 0x17e43f785ea8153 0x2be06f810c8157 0xafc160813302d1 0x10640c180f281d3)) (q (w 0x9e445640eb86d6 0xc15b80f681e7 0x1b2c26386d2821b 0x4be14a81048253) (w 0x2ae3d180ab0d89 0x9e409d80eb0f81 0xc01480ab0252 0x1b141b580f28277))) (q (q (w 0x1e8405583f70a12 0x4ec03840ab8f46 0xa4055800307ee 0xadc21540718796) (w 0xa40048003098e 0xa440a040f38796 0x4ba074c0e902ce 0x55405540f381e6)) (q (w 0x1172055c6c50d4a 0x1c209dc6d909a6 0x131c359407181e6 0x4a4038815506fa) (w 0x3cc00180290156 0x1a4a038c021025e 0xfb41fc834504aa 0xf6422540ab8a26)))))))) (q (q (q (q (q (q (q (w 0x181c15687e710da 0x2ac0d084210722 0xdac289810d08e6 0x11cc2e181a08157) (w 0x1a743ae808105de 0xdac28980030156 0x20603880290012 0x52c1f280e90d25)) (q (w 0x1c42aa808102aa 0x23430388de8103 0xbbc289855509ea 0x37435f40ab88e6) (w 0xc36586910156 0x19c2055c0290012 0x53c0ac86b501d2 0x155404086910156))) (q (q (w 0x206097802100e2 0x4aa055c0290185 0x95435882790246 0x1ba061c02109ea) (w 0x9e415680eb07da 0x8407b86b10d26 0x1c406181550296 0x5ba038c0810156)) (q (w 0xdac0aa810f0276 0x1a72061c47305de 0x1d8c06180e98042 0x4e405580710eba) (w 0x43a038c0810006 0x2060aa889508ba 0x1ad433882ad00c1 0x1860a781590ab6)))) (q (q (q (w 0x99c061c0210d21 0x1c6097807101d7 0x1ab2079c0210d65 0x84354410f8042) (w 0x4ae01086a28253 0x19a097c02911b1 0x4bc116813b8782 0x52e038841500ca)) (q (w 0x1d6c3b284f501f1 0xf043aa80e30176 0xc12a875d0aca 0x1c4097814b04f2) (w 0x2400c813a8177 0x6620a802900ca 0x36a019c0330d49 0xe4442c840b055a))) (q (q (w 0x24441e540cd819a 0x72c4948377019a 0x159434e83c10d46 0xcc07b80030042) (w 0x2ec00c82790052 0x9443b6401980e2 0x3aa038c4ad0ffa 0x243d040198032)) (q (w 0xf842b0805e8013 0xc3df80bb8526 0xa4c1f0805e819b 0x131c032880b00bf) (w 0x205402f40e38012 0x17e06680e30f96 0xbf4377811d03c1 0x843b8816500ca))))) (q (q (q (q (w 0x64066805f0ab6 0x4aa02fc0290012 0x8b402f80cd91c6 0x202fc0290012) (w 0x168425e837f0036 0x1f9c01c88910f9a 0x108401b86070c16 0xdac23982ef112e)) (q (w 0x48426382948003 0x127405e401b825e 0x18fc12384d103e6 0x182430687df0fda) (w 0xdac210814904b2 0x124c06b83f9029e 0x14143d886e908da 0x1f0403d812302ca))) (q (q (w 0xde00187a70df6 0x6c4c4806f0ec9 0x95409783f907da 0x600081a08073) (w 0x53c36e82f702c9 0xe418182550002 0x17c097801b006e 0x44a000c2950032)) (q (w 0x6e23980ad1092 0x84349855b026d 0x4141fc83f701e6 0x41f680290066) (w 0x273c10640378032 0x16bc0a885f113c2 0x6841d58161031a 0xb64070822b0b4e)))) (q (q (q (w 0x6c007869d05be 0x10a424980cb0d26 0x48c2ad812902ca 0xdac17786ad0272) (w 0x1aac26386b309ea 0xc1e181350006 0x41402f80330032 0xde01b80290002)) (q (w 0xda01cc565023d 0x8434940378782 0x2f627a8122815b 0x624065c0f30252) (w 0xcc09580f7098e 0x17c0148001020a 0x141c0854001806e 0xde01b80cc8053))) (q (q (w 0x412a80270071 0x15940b240278032 0x1de40654039815a 0x8434e80e1013a) (w 0xdc055810d0072 0x601380190002 0x6610689db0b65 0x9e25983fb0a79)) (q (w 0x8e02880230ee9 0xde179804f0619 0x1e8201cc0670f25 0x4cc057405184ee) (w 0x1a2c051836880bf 0x146028879680cf 0x95a051c0390f11 0x3b402c40ab89b2)))))) (q (q (q (q (q (w 0xaa40df890680b3 0x39c07f40af8002 0x33600081c48197 0x32a049c1dd0125) (w 0x224404940cb8002 0x181c30587ed0fce 0xbbc06c88df0c12 0x42ae81428127)) (q (w 0x574099800681af 0x7d400882110202 0x411d81e70196 0x46c0bf87e0800f) (w 0x26c04840cb8002 0x1ce0a780728123 0x32a018c0310235 0x26e000823b03ce))) (q (q (w 0x79c00080070061 0x1aca018c0010476 0x32e05e8031139a 0x2b2070c0010285) (w 0xb0c0bd81a50282 0x15841548209095a 0x407b82fd024e 0x126c2c6883681c7)) (q (w 0x283c3fe81d507e2 0x142425680cf00b6 0x2f406586b30ca6 0x43c0718003026a) (w 0x4e401080f706d6 0x22005c0010016 0x10c36140cb845a 0xc41b5827100ba)))) (q (q (q (w 0x2bc3ca87930a12 0x1c11d81e7017a 0x402e40e78002 0x554239806281d7) (w 0x42568197014a 0x197430788de80c7 0x283a076c5090a4a 0x8e4076841708e6)) (q (w 0x9bc18f802707e2 0x142429286530ffa 0x12b40ae81eb00c6 0x4018827101ce) (w 0x18e1b5814c804f 0x39e000805d0061 0x1b4c0f5815500c5 0x205407380bd02ba))) (q (q (w 0x3e40188271004e 0x1c0f3823b03be 0x142402140278002 0x1741b587bf0d96) (w 0x3e4013807b015e 0x79c01881df04e2 0x4e400180070476 0x1bba013c0010016)) (q (w 0x176000868d0336 0x9c41b580430d7d 0x1d8c284809b01ce 0x79c05e80af0eca) (w 0x2c00387550476 0x3ea005c001004e 0x40ad40278002 0x1ee000811a80c7))))) (q (q (q (q (w 0x2e204dc0010189 0x406340af8002 0x31600081468173 0xaa2063c00102e9) (w 0x40ae40e78002 0x256000809481db 0x65207dc0010309 0x405a40ff8002)) (q (w 0x40600081b6816b 0x75a085c001024d 0x40ef410d8002 0x46e00081928227) (w 0x74a08ec0010401 0x40b8411f8002 0x48e00082028243 0x52093c0010445))) (q (q (w 0x40a240158002 0x4d6000819a825f 0x6ba05bc001016d 0x411341378002) (w 0x506000823a8277 0x4c20a1c00103e1 0x411741318002 0x4960008124828b)) (q (w 0x4420a3c0010361 0x3ac03140018002 0x52600581048223 0x2c3d680e70061) (w 0x62c3bd86528297 0x2504002852509b2 0x12b423986c70572 0x14143d3827101d6)))) (q (q (q (w 0xc27c803103ce 0x2c3c481490282 0x160a58509000e 0x140108007078d) (w 0xc6041838c800b 0x20e089856501f1 0x1c002814103ce 0x1405e87ae800b)) (q (w 0x5040f380830016 0xab40374005800e 0x2e400840078816 0x2074234400b815e) (w 0x3ac0c3406f8842 0x37c0a384ba8107 0x2f6092807a815f 0x47409080df8022))) (q (q (w 0x4405c80bc81f3 0x2de05b80de8023 0x4204dc09b0221 0x2d40644011823a) (w 0x8406280890262 0xa8424f408981ce 0x16b205ac14f07fe 0x23b205cc27b04ea)) (q (w 0x1aaa05ec4d51046 0xc2e886a901fa 0x23dc03540c9800a 0x1540a3808480d7) (w 0x90407580950106 0x142e4878a80ab 0xbf2042c79302d6 0x5c04840958192))))))) (q (q (q (q (q (q (w 0x33c02283f10622 0x1ecc3db850900b6 0x5e00284ad06d6 0x163418589c700cd) (w 0xfec43687fd0c86 0x272c2e685d507e2 0x8f434680530116 0xf4c02a8495092e)) (q (w 0x40c16d87c30dde 0xdac03980170852 0x14e403584ad0042 0x1efa00bc0050272) (w 0x25400b87b10206 0xf41b583b9010a 0x3ac08680b7006a 0x5e00280210006))) (q (q (w 0x1b4202ac0210129 0x143c989910ab2 0x21b43fe80c080cf 0x10c3038a3d0172) (w 0xc4436481ff02aa 0x1d402d83f10902 0x12b40678a0f008a 0x29c002850906d6)) (q (w 0xdac096805500ce 0x14e400b83b9007a 0x1d200bc0050006 0x1e9c032804388e2) (w 0x1400180170f4a 0x116071869c802f 0x143ad80730dcd 0x1d5403986e080ab)))) (q (q (q (w 0x1bcc060801880b7 0x125424b808b0bd6 0x18a431d86650902 0x4bc1e985cf0c12) (w 0x154214805b05b6 0x147401084ad008a 0x661b5813901ce 0xa8408480bd1179)) (q (w 0x1d74374814f07fe 0x6407b87b10f1a 0x66002836b0006 0x594044805f0585) (w 0x1161dc856101ce 0x1a1202ac5b90115 0x4bc2e7808b020e 0xb6c01086a701ce))) (q (q (w 0x643c480050f4a 0xee4483846d008a 0x5e27c80170ac2 0x2403680430f31) (w 0x1d52004c005002e 0x131c07b40178096 0xa7c01180aa8033 0x21e44488263074e)) (q (w 0x181c30587df0fce 0x964210806f0c12 0x241c06c846d06d6 0x158405d80fb06fa) (w 0x1efc3d887bb01ce 0xfdc09c80dd098e 0x1400c80030042 0x8e0048003013e))))) (q (q (q (q (w 0x1400184c70f61 0x4f40e681c08087 0x1fcc0cf865306e2 0xbc2378025048a) (w 0xfdc36686cb004b 0xbe24981390a12 0x1ba2022c2450091 0x17c0418045016a)) (q (w 0x26c0b68147018a 0x124c503802f019a 0xc28483f70086 0x8c059801901ba) (w 0x131c0b540198012 0x8e00c8009045a 0x194c3fe87e901ed 0xbe00281290e26))) (q (q (w 0x143c5804b0f61 0x1e3c012878c8087 0xfdc06e813904b6 0x9602184930a12) (w 0x8c0178003002e 0x943ae80090032 0x64011802f0006 0x34c2b940178012)) (q (w 0x175446283110882 0x100431780a9006a 0x1e417780110806 0x12b423780e701ca) (w 0x1eb400187a70852 0x1dbc00481050f4a 0x4600280170f52 0x25fc3b6839f04b9)))) (q (q (q (w 0x21b43fe8071047e 0x12b421480110a12 0x1e9400187a708de 0x2400b810501ba) (w 0x194c3894019800a 0x1e9400880190047 0x5c3ac8005002e 0x14241bb80568023)) (q (w 0x11bc2568429045a 0x443c480030f4e 0x1400b87a50012 0x443c4822d0046) (w 0x1400b87a50012 0xeec004c0170eb2 0x144023806c8023 0x2420a80110f32))) (q (q (w 0xf040044011800a 0x8b41e080a2802f 0x660088009082a 0x24094804701ed) (w 0x1b9a011c0050032 0x1400882370236 0x594374400d801a 0x1e34009809d0d96)) (q (w 0x8c2b2800d0f62 0xc00c80110012 0x11c3ae400d800a 0xc00b800d0eb6) (w 0x2600280090032 0x39c289814302c5 0x460a3819c801b 0x26c07580cd09d6)))))) (q (q (q (q (q (w 0x49c1cb80fe8027 0x18fc1108136802f 0x20fc304860d139e 0x21c09b401983fe) (w 0x25c00a40238fda 0x962e789c2802b 0xbe0ac80530db1 0x9c1cb84eb0201)) (q (w 0x20543e580e700f6 0x9e004802d0f2a 0x181c011886d0615 0x9c46f80238c12) (w 0x11c421487c70eca 0x55400187c10f72 0x1e5401680cd0da6 0x9e002800901e6))) (q (q (w 0x4bc2e7808b02ad 0x2054350847101e6 0x9c07e87cb01ce 0x1ee43d780030f82) (w 0x5a013c0050012 0x3140094017800a 0x4e2ad84f50136 0x1ec0a280c50021)) (q (w 0x462ad84f500c6 0x11b401582a30895 0x554049402b9196 0x1e6436487b101ba) (w 0x4a43ad87b70f4a 0x232c23680030f66 0x4c00b83b90272 0x2b2016c005004e)))) (q (q (q (w 0x17c0ec82bd055a 0xe542b9813b06fe 0xc9407c8011006a 0xcc2ad84f50006) (w 0x1400980c30772 0x3b4155803e8087 0xb6416f83110086 0x10a400d800f00d2)) (q (w 0x3a407b849305de 0x840858033021e 0x4e4465846d0ab6 0x3e004836b0772) (w 0x8ac0c8818b015d 0x14c02f805d057a 0xe54487813b009a 0x13d41928011012e))) (q (q (w 0xbbc465846d0ab6 0x1e8406e80030f7e 0x5c36881550772 0xfaa00dc0050026) (w 0x17343ef87e706da 0xb540b6890d0b9e 0x232c236839b0246 0x243a01fc4e905de)) (q (w 0x25c00580c700b2 0x3b409988cb08da 0x288c244801e8017 0x26405087e710da) (w 0x14c03e890f0b9a 0x55406e82ef06d6 0x1fc1b080da803f 0xcf400f868d026a))))) (q (q (q (q (w 0x3c41f481a9064e 0x145c0058123007e 0x3b415581330056 0x37421481550036) (w 0x1efc3e186d105de 0x156c00187630f42 0xee409c88cb08da 0x3c1b58013002e)) (q (w 0x7fa005c027005a 0x1d5c3ce86c50046 0x6e21488cb08da 0x1ad409a802f0ce1) (w 0x11b42ad8061146e 0x7e17780131196 0x24c30487ed1355 0x11b400f815503fe))) (q (q (w 0x20435f401f9196 0x6c177801f01ba 0x4e4465846d0852 0x3c1b580130772) (w 0x1b2c1be80188037 0x2c249801b01ea 0x84001836b001e 0x9c00988cb08da)) (q (w 0x542e7400b805a 0x3e029807d121e 0x3c00ac0e10d09 0x374465846d0ab6) (w 0x1e5c17780210d4e 0x19400187a70772 0x52007c027002e 0x9c2ad800f06de)))) (q (q (q (w 0x156c0a98014801f 0x3c01086a7004e 0xb400587590d8e 0x32005c0270026) (w 0x3600280270ab6 0xab409f80290a9d 0x11b42ad86e113be 0x1e4c3c584931196)) (q (w 0x2c2007c0050012 0x16042e0830b0a1a 0x1f7c3f6886d13e6 0x93c46f86090c0e) (w 0x1e4c249800f029e 0xf1c214836b001a 0x1d543c7878b0f12 0x4e4005812b0f1a))) (q (q (w 0x232c23680210006 0x3da005c005004e 0x84085812901fa 0x3e00480050016) (w 0x219449282ed0229 0xd4029802f0082 0x1a1c0a780d5012e 0x3843738011016e)) (q (w 0x156c00080eb021a 0x3c1b588cb08da 0xc3d8875b0f66 0x600280270016) (w 0x21b444880370061 0x1824303860b1056 0x1b24052815511be 0xc3d987b10002))))))))) (q (q (q (q (w 0x9c00588cb08da 0x6002800f06d6 0x38409780250d19 0x232c236855b01d6) (w 0x416d800f001a 0x72008c0270016 0x47c0d68497036a 0xc1c185825f0232)) (q (w 0x21b42e9862100ba 0x17a4029804f0b2e 0x10408b85ed0bc6 0x2940aa821b0392) (w 0x1f0c21480110da2 0x11b42ad80030f7e 0xdac00681391196 0x2c00082db001e))) (q (q (w 0x3843394011804e 0x156c0a7815902fa 0x9c0058389078e 0x1d8a007c00f0042) (w 0x400780ef0022 0x52000c00b001a 0x2fc31185d50116 0x1e9c353806505b6)) (q (w 0x2c00680010f4a 0x9c465855b08da 0x600280210006 0x3a41c887790255) (w 0xcc07b80070782 0xeec01080f30252 0x2e00480050002 0x2400083c10f29)))) (q (q (q (w 0x3440b68122801b 0x173404b87df011a 0x124c186890f0b9e 0x1b0c0a9836f05de) (w 0x1e343c587870072 0xec21f868102ee 0x13d406b80070782 0xeec001803d001a)) (q (w 0x1400580010aca 0x374047861a801b 0xbbc3bc80770b32 0x1e8c35084930852) (w 0x2c3c187b90f82 0xeec00680cb0a3a 0x14001803d0002 0x54c0cc40098012))) (q (q (w 0x1e6434386c906ee 0x5dc01d80d7001a 0x2400083bb000e 0x1a0a007c0050016) (w 0x32c3bc80bf00aa 0x5dc06b8003007a 0x2400083bb000e 0x3400782db0016)) (q (w 0x12843654005800a 0x144b586890dd2 0xec0bb800f05b6 0xe2400480d7000e) (w 0x41dd800b001a 0x6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h46 h56 h58 h59 h64 h80 h91 h96 h108 h120 h122 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1167 85),Z2394,Z3739⟩,⟨(R Z403 u80 80),(R u96 Z1529 96),(R u37 (R u21 Z2710 21) 37),Z3907⟩,⟨(R u28 Z573 28),(R u36 Z1821 36),(R u124 (R u108 Z3086 108) 124),Z3996⟩,⟨Z926,(R u121 Z2093 121),Z3341,Z4100⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1248 57),(R (R Z2460 u44 44) u64 64),Z3780⟩,⟨Z470,Z1572,Z2796,Z3927⟩,⟨(R Z670 u69 69),(R u101 Z1898 101),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z4018 u20 20) u91 91)⟩,⟨Z1018,Z2185,Z3500,Z4131⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1337 u92 92) u122 122),Z2586,Z3830⟩,⟨Z501,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2855 u120 120),Z3948⟩,⟨(R Z772 u80 80),Z1958,(R (R Z3234 u59 59) u64 64),Z4040⟩,⟨(R u85 Z1068 85),(R u124 (R u108 Z2261 108) 124),Z3582,Z4153⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1475 85),Z2641,Z3880⟩,⟨Z531,Z1729,(R u121 Z2935 121),Z3970⟩,⟨(R u21 (R u1 Z847 1) 21),(R u56 Z2019 56),(R u124 (R u96 Z3303 96) 124),(R Z4060 u91 91)⟩,⟨(R u85 Z1107 85),Z2374,Z3670,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1180,Z2414,Z3759⟩,⟨(R u1 Z411 1),(R u96 Z1537 96),(R u101 (R u85 Z2736 85) 101),Z3911⟩,⟨(R Z587 u44 44),(R (R u36 Z1840 36) u44 44),(R u57 Z3106 57),Z4000⟩,⟨Z934,Z2117,Z3432,Z4115⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),(R u57 Z2490 57),Z3786⟩,⟨Z475,(R u96 Z1587 96),(R Z2803 u120 120),Z3932⟩,⟨(R Z694 u46 46),(R u37 Z1911 37),(R (R Z3183 u46 46) u58 58),(R Z4024 u20 20)⟩,⟨(R Z1036 u92 92),(R (R Z2194 u44 44) u59 59),Z3521,Z4135⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1347 28),(R Z2592 u122 122),Z3840⟩,⟨Z507,(R u37 (R u1 Z1677 1) 37),(R (R u56 Z2880 56) u64 64),Z3953⟩,⟨Z778,(R u37 Z1972 37),Z3258,Z4044⟩,⟨Z1076,(R Z2299 u46 46),Z3613,Z4161⟩⟩,⟨⟨Z300,(R u85 Z1488 85),Z2645,Z3884⟩,⟨Z543,Z1765,(R u121 Z2940 121),Z3974⟩,⟨(R u85 (R u65 Z873 65) 85),(R u56 Z2027 56),Z3318,Z4082⟩,⟨Z1128,Z2379,Z3712,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,Z2429,Z3763⟩,⟨(R u65 Z449 65),(R u96 Z1541 96),Z2753,Z3918⟩,⟨Z622,(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57),Z4004⟩,⟨(R Z957 u20 20),(R (R Z2142 u46 46) u58 58),Z3439,Z4119⟩⟩,⟨⟨(R u65 Z70 65),(R u28 Z1300 28),Z2541,Z3792⟩,⟨Z480,Z1599,(R u56 Z2813 56),Z3938⟩,⟨(R Z720 u80 80),(R u101 Z1933 101),(R Z3206 u122 122),(R Z4028 u20 20)⟩,⟨(R Z1041 u92 92),(R u108 Z2201 108),Z3547,Z4141⟩⟩,⟨⟨(R u36 Z156 36),Z1358,Z2607,Z3868⟩,⟨Z515,(R u101 (R u65 Z1703 65) 101),(R (R u56 Z2885 56) u64 64),Z3959⟩,⟨Z786,(R u101 Z1988 101),Z3262,(R Z4051 u91 91)⟩,⟨(R u21 Z1081 21),(R u101 Z2320 101),Z3654,(R u21 Z1081 21)⟩⟩,⟨⟨Z343,Z1500,(R u36 Z2650 36),Z3896⟩,⟨Z556,(R u36 Z1774 36),(R u121 Z2944 121),Z3980⟩,⟨(R Z904 u20 20),(R u56 Z2031 56),Z3325,Z4086⟩,⟨(R u21 Z1132 21),Z2385,Z3718,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1225 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3774⟩,⟨Z460,Z1545,(R u56 Z2767 56),(R Z3922 u20 20)⟩,⟨Z647,(R u101 Z1892 101),(R u121 Z3144 121),Z4014⟩,⟨Z981,(R u108 Z2158 108),Z3467,Z4125⟩⟩,⟨⟨(R u1 Z102 1),Z1320,(R Z2565 u58 58),Z3826⟩,⟨Z495,(R u96 Z1647 96),Z2824,Z3942⟩,⟨Z749,(R u101 Z1938 101),Z3211,(R Z4034 u91 91)⟩,⟨(R u85 Z1061 85),(R u124 (R u108 Z2252 108) 124),Z3569,Z4147⟩⟩,⟨⟨Z179,(R u21 Z1449 21),(R Z2619 u59 59),Z3876⟩,⟨Z520,(R u36 Z1724 36),(R u57 Z2926 57),(R Z3963 u20 20)⟩,⟨Z795,(R u101 Z1998 101),(R u124 Z3296 124),(R Z4056 u91 91)⟩,⟨(R u85 Z1103 85),Z2367,Z3663,(R u85 Z1103 85)⟩⟩,⟨⟨Z366,Z1519,Z2677,(R Z3900 u20 20)⟩,⟨Z567,Z1808,(R u124 (R u121 Z3028 121) 124),Z3984⟩,⟨Z922,(R u57 Z2070 57),Z3333,Z4090⟩,⟨(R u85 Z1156 85),Z2389,Z3724,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1168 85),Z2399,Z3752⟩,⟨(R Z404 u80 80),(R u96 Z1530 96),(R u37 (R u21 Z2716 21) 37),Z3908⟩,⟨(R u28 Z577 28),(R u36 Z1822 36),(R u124 (R u108 Z3095 108) 124),Z3997⟩,⟨Z927,(R u121 Z2100 121),Z3372,Z4101⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1251 57),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3782⟩,⟨Z471,(R Z1574 u32 32),Z2797,Z3929⟩,⟨Z671,(R u101 Z1901 101),(R (R Z3180 u58 58) u64 64),(R Z4020 u20 20)⟩,⟨Z1028,Z2188,Z3501,Z4132⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1338 u92 92) u122 122),(R Z2588 u122 122),Z3831⟩,⟨Z502,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2856 u120 120),Z3950⟩,⟨(R Z773 u80 80),(R u37 Z1959 37),(R (R Z3236 u59 59) u64 64),Z4041⟩,⟨(R u85 Z1069 85),(R u124 (R u108 Z2265 108) 124),Z3598,Z4158⟩⟩,⟨⟨Z287,(R u85 Z1482 85),Z2642,Z3881⟩,⟨Z532,Z1755,(R u121 Z2936 121),Z3971⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2022 36),(R u96 Z3306 96),(R Z4063 u91 91)⟩,⟨(R u85 Z1108 85),Z2376,Z3707,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,Z2418,Z3760⟩,⟨(R u65 Z434 65),(R u96 Z1538 96),(R u101 (R u85 Z2742 85) 101),Z3913⟩,⟨(R u108 Z606 108),(R (R u36 Z1842 36) u44 44),(R u57 Z3111 57),Z4001⟩,⟨Z936,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3433,Z4116⟩⟩,⟨⟨(R u65 Z66 65),(R Z1282 u91 91),Z2511,Z3787⟩,⟨Z477,(R u96 Z1588 96),Z2806,Z3933⟩,⟨(R Z697 u46 46),(R u37 Z1912 37),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4025 u20 20)⟩,⟨(R Z1037 u92 92),(R (R Z2195 u44 44) u59 59),Z3524,Z4136⟩⟩,⟨⟨Z139,(R u28 Z1349 28),(R Z2593 u122 122),Z3854⟩,⟨Z509,(R u37 (R u1 Z1678 1) 37),(R (R u56 Z2881 56) u64 64),Z3954⟩,⟨Z781,(R u101 Z1985 101),Z3259,Z4045⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3620,Z4167⟩⟩,⟨⟨Z331,(R u85 Z1490 85),Z2646,Z3885⟩,⟨Z545,(R u36 Z1770 36),(R u121 Z2941 121),Z3975⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 (R u36 Z2028 36) 56),Z3319,Z4083⟩,⟨Z1129,Z2381,Z3713,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1216 96),Z2430,Z3764⟩,⟨(R u65 Z450 65),(R u96 Z1542 96),(R u56 Z2764 56),Z3919⟩,⟨(R Z639 u5 5),(R u101 Z1889 101),(R u121 Z3132 121),Z4006⟩,⟨Z968,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3446,Z4122⟩⟩,⟨⟨(R u65 Z71 65),Z1305,Z2547,Z3816⟩,⟨Z486,(R u96 Z1634 96),(R u56 Z2814 56),Z3939⟩,⟨(R Z721 u80 80),(R u101 Z1934 101),(R Z3207 u122 122),(R Z4029 u20 20)⟩,⟨(R u21 Z1046 21),(R u108 Z2205 108),Z3550,Z4142⟩⟩,⟨⟨(R u36 Z159 36),(R Z1367 u59 59),(R Z2615 u59 59),Z3873⟩,⟨Z516,(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),Z3960⟩,⟨Z788,(R u101 Z1995 101),Z3263,(R Z4052 u91 91)⟩,⟨(R u21 Z1083 21),Z2325,Z3656,(R u21 Z1083 21)⟩⟩,⟨⟨Z346,Z1507,(R u56 (R u36 Z2653 36) 56),Z3897⟩,⟨(R Z562 u91 91),(R u36 Z1775 36),(R (R u121 Z2945 121) u122 122),(R Z3981 u20 20)⟩,⟨(R Z906 u20 20),(R (R Z2058 u100 100) u120 120),Z3327,Z4087⟩,⟨(R u21 Z1133 21),Z2386,Z3719,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1231 u120 120),(R (R Z2457 u44 44) u46 46),Z3775⟩,⟨Z463,Z1553,(R u56 Z2768 56),Z3923⟩,⟨Z648,(R u101 Z1894 101),Z3155,Z4015⟩,⟨(R Z983 u91 91),(R Z2168 u122 122),Z3488,Z4126⟩⟩,⟨⟨(R u1 Z103 1),Z1322,(R Z2567 u58 58),Z3827⟩,⟨Z496,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2832,(R Z3943 u20 20)⟩,⟨Z762,(R u101 Z1939 101),Z3225,Z4036⟩,⟨(R u85 Z1062 85),(R u124 (R u108 Z2255 108) 124),Z3570,Z4148⟩⟩,⟨⟨Z181,(R u21 Z1452 21),Z2630,Z3877⟩,⟨Z521,(R u36 Z1726 36),(R u57 Z2927 57),Z3964⟩,⟨Z830,(R u101 Z2000 101),(R u124 (R u96 Z3297 96) 124),(R Z4057 u91 91)⟩,⟨(R u85 Z1104 85),Z2369,Z3665,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z400 u80 80),Z1520,(R u124 Z2682 124),Z3901⟩,⟨(R u28 Z568 28),Z1811,(R u121 Z3037 121),(R Z3985 u91 91)⟩,⟨Z923,(R u57 Z2074 57),Z3335,Z4092⟩,⟨(R u85 Z1157 85),Z2390,Z3733,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1170 85),Z2401,Z3756⟩,⟨(R Z405 u80 80),Z1532,(R u37 (R u21 Z2719 21) 37),Z3909⟩,⟨(R u28 Z579 28),(R u36 Z1825 36),(R u124 (R (R Z3100 u92 92) u122 122) 124),Z3998⟩,⟨Z929,(R u121 Z2106 121),Z3412,Z4102⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1268 121),(R u108 Z2472 108),Z3783⟩,⟨Z472,(R u96 Z1582 96),Z2798,Z3930⟩,⟨Z677,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z4021 u20 20)⟩,⟨Z1031,(R (R Z2191 u44 44) u59 59),Z3505,Z4133⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1340 u92 92) u122 122),(R Z2589 u122 122),Z3833⟩,⟨Z504,(R u37 (R u1 Z1666 1) 37),(R u56 Z2862 56),Z3951⟩,⟨(R Z774 u80 80),(R u37 Z1961 37),(R Z3237 u59 59),Z4042⟩,⟨(R u85 Z1073 85),(R u124 (R u108 Z2268 108) 124),Z3603,Z4159⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1484 85),Z2643,Z3882⟩,⟨Z539,Z1758,(R u121 Z2938 121),Z3972⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 (R u36 Z2023 36) 56),(R u124 (R u96 Z3309 96) 124),(R Z4064 u91 91)⟩,⟨(R u85 Z1109 85),Z2377,Z3708,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1203 u20 20) u32 32),Z2420,Z3761⟩,⟨(R u65 Z437 65),(R u96 Z1539 96),(R u101 (R u85 Z2745 85) 101),Z3916⟩,⟨(R (R Z612 u80 80) u92 92),(R (R u36 Z1843 36) u44 44),(R u57 Z3112 57),Z4002⟩,⟨Z954,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3436,Z4117⟩⟩,⟨⟨(R u65 Z67 65),Z1288,(R u121 Z2516 121),Z3789⟩,⟨Z478,(R u96 Z1589 96),(R u56 Z2811 56),Z3934⟩,⟨(R Z718 u80 80),(R u37 Z1915 37),Z3199,(R Z4026 u20 20)⟩,⟨(R Z1039 u92 92),(R u108 Z2198 108),Z3525,Z4139⟩⟩,⟨⟨Z141,Z1352,Z2594,Z3861⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),(R u56 Z2882 56),Z3955⟩,⟨Z782,(R u101 Z1986 101),Z3260,Z4048⟩,⟨(R u21 Z1078 21),(R u101 Z2311 101),Z3652,(R u21 Z1078 21)⟩⟩,⟨⟨Z334,(R u85 Z1493 85),Z2647,Z3886⟩,⟨Z547,(R u36 Z1771 36),(R u121 Z2942 121),Z3976⟩,⟨Z883,(R u36 Z2029 36),Z3321,Z4084⟩,⟨(R u21 Z1130 21),Z2382,Z3715,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1219 96),Z2435,Z3769⟩,⟨Z455,Z1543,(R u56 Z2765 56),Z3920⟩,⟨(R Z644 u5 5),(R u101 Z1890 101),(R u121 Z3138 121),Z4007⟩,⟨Z969,(R u108 Z2147 108),Z3447,Z4123⟩⟩,⟨⟨Z88,(R Z1313 u58 58),(R Z2562 u58 58),Z3823⟩,⟨Z488,(R u96 Z1636 96),(R u56 Z2815 56),Z3940⟩,⟨(R Z723 u80 80),(R u101 Z1936 101),(R Z3209 u122 122),(R Z4032 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2214,Z3551,Z4143⟩⟩,⟨⟨Z173,(R u28 Z1397 28),(R Z2616 u59 59),Z3874⟩,⟨Z518,Z1712,(R u57 Z2924 57),Z3961⟩,⟨Z790,(R u101 Z1996 101),(R u124 Z3291 124),(R Z4054 u91 91)⟩,⟨(R u21 Z1085 21),Z2361,Z3658,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1510,(R u56 (R u36 Z2659 36) 56),Z3898⟩,⟨Z565,Z1782,(R u124 (R u121 Z3026 121) 124),(R Z3982 u20 20)⟩,⟨Z920,Z2064,Z3328,Z4088⟩,⟨(R u21 Z1142 21),Z2387,Z3721,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1235,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3776⟩,⟨Z466,Z1566,Z2771,(R Z3924 u91 91)⟩,⟨Z656,(R u101 Z1895 101),Z3158,Z4016⟩,⟨(R Z988 u91 91),Z2170,Z3491,Z4127⟩⟩,⟨⟨(R u1 Z104 1),Z1331,Z2568,Z3828⟩,⟨Z497,(R u96 (R Z1654 u92 92) 96),Z2849,Z3944⟩,⟨Z764,(R u101 Z1940 101),(R (R Z3232 u59 59) u64 64),Z4037⟩,⟨(R u85 Z1065 85),(R u108 Z2256 108),Z3578,Z4149⟩⟩,⟨⟨Z184,(R u21 Z1456 21),Z2636,Z3878⟩,⟨Z522,(R u36 Z1727 36),(R u57 Z2928 57),(R Z3965 u91 91)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2016 36),(R u96 Z3300 96),(R Z4058 u91 91)⟩,⟨(R u85 Z1105 85),Z2371,Z3666,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z401 u80 80),(R Z1521 u32 32),(R u124 Z2688 124),(R Z3902 u91 91)⟩,⟨Z570,(R Z1813 u100 100),(R u121 Z3039 121),(R Z3986 u91 91)⟩,⟨Z924,(R u57 Z2076 57),Z3337,Z4093⟩,⟨(R u85 Z1159 85),Z2391,Z3735,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1171 85),Z2408,Z3758⟩,⟨(R u1 Z408 1),Z1533,(R u37 (R u21 Z2720 21) 37),Z3910⟩,⟨(R u28 Z582 28),(R (R u36 Z1839 36) u44 44),Z3105,Z3999⟩,⟨Z932,Z2112,Z3415,Z4114⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1271 121),Z2488,Z3784⟩,⟨Z474,(R u96 Z1583 96),(R Z2802 u120 120),Z3931⟩,⟨Z683,Z1905,(R (R Z3182 u46 46) u64 64),(R Z4023 u20 20)⟩,⟨Z1034,(R (R Z2193 u44 44) u59 59),Z3517,Z4134⟩⟩,⟨⟨(R u65 Z129 65),(R u28 Z1346 28),(R Z2591 u122 122),Z3835⟩,⟨Z505,(R u37 (R u1 Z1672 1) 37),(R u56 Z2865 56),Z3952⟩,⟨(R Z775 u80 80),(R u37 Z1969 37),Z3245,Z4043⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 (R Z2271 u100 100) 108),Z3609,Z4160⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1487 85),Z2644,Z3883⟩,⟨Z542,(R Z1760 u100 100),(R u121 Z2939 121),Z3973⟩,⟨(R u85 (R u65 Z868 65) 85),(R u56 Z2025 56),Z3317,Z4081⟩,⟨(R u85 Z1111 85),Z2378,Z3710,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1213 96),Z2427,Z3762⟩,⟨(R u65 Z441 65),(R u96 Z1540 96),(R u101 (R u85 Z2746 85) 101),Z3917⟩,⟨Z618,(R (R u36 Z1844 36) u44 44),(R u57 Z3117 57),Z4003⟩,⟨Z956,(R (R Z2141 u44 44) u58 58),Z3437,Z4118⟩⟩,⟨⟨(R u65 Z69 65),Z1294,Z2537,Z3791⟩,⟨Z479,Z1595,(R u56 Z2812 56),Z3935⟩,⟨(R Z719 u80 80),(R u101 Z1932 101),(R Z3205 u122 122),(R Z4027 u20 20)⟩,⟨(R Z1040 u92 92),(R u108 Z2200 108),Z3546,Z4140⟩⟩,⟨⟨(R u36 Z150 36),Z1353,Z2598,Z3866⟩,⟨Z513,(R u101 (R u65 Z1698 65) 101),(R (R u56 Z2884 56) u64 64),Z3956⟩,⟨Z784,(R u101 Z1987 101),Z3261,Z4049⟩,⟨(R u21 Z1080 21),(R u101 Z2317 101),Z3653,(R u21 Z1080 21)⟩⟩,⟨⟨Z335,Z1496,(R u56 Z2648 56),Z3895⟩,⟨Z551,(R u36 Z1773 36),(R u121 Z2943 121),Z3979⟩,⟨Z901,(R u56 (R u36 Z2030 36) 56),Z3322,Z4085⟩,⟨(R u21 Z1131 21),Z2383,Z3716,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1222 96),Z2444,Z3773⟩,⟨Z459,Z1544,(R u56 Z2766 56),Z3921⟩,⟨Z645,(R u101 Z1891 101),(R u121 Z3143 121),Z4013⟩,⟨Z972,(R u108 Z2156 108),Z3458,Z4124⟩⟩,⟨⟨(R u1 Z90 1),Z1319,(R Z2563 u58 58),Z3825⟩,⟨Z491,(R u96 Z1641 96),Z2823,Z3941⟩,⟨Z747,(R u101 Z1937 101),(R Z3210 u122 122),(R Z4033 u20 20)⟩,⟨(R u85 Z1060 85),Z2222,Z3566,Z4146⟩⟩,⟨⟨Z175,(R (R (R u28 (R Z1416 u20 20) 28) u32 32) u60 60),(R Z2618 u59 59),Z3875⟩,⟨Z519,(R u36 Z1723 36),(R u57 Z2925 57),Z3962⟩,⟨Z792,(R u101 Z1997 101),(R u96 Z3294 96),(R Z4055 u91 91)⟩,⟨(R u21 Z1086 21),Z2365,Z3661,(R u21 Z1086 21)⟩⟩,⟨⟨Z353,Z1518,(R u124 Z2675 124),Z3899⟩,⟨Z566,Z1785,(R u124 (R u121 Z3027 121) 124),Z3983⟩,⟨Z921,(R u57 Z2067 57),Z3331,Z4089⟩,⟨(R u21 Z1144 21),Z2388,Z3722,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1239 57),(R (R Z2459 u46 46) u64 64),Z3778⟩,⟨Z469,Z1571,Z2778,Z3926⟩,⟨(R Z669 u69 69),(R u101 Z1896 101),Z3167,(R Z4017 u20 20)⟩,⟨Z1016,Z2181,Z3495,Z4128⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1336 u92 92) u122 122),Z2580,Z3829⟩,⟨Z499,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2850,(R Z3945 u91 91)⟩,⟨(R Z771 u80 80),(R u101 Z1941 101),(R (R Z3233 u59 59) u64 64),Z4039⟩,⟨(R u85 Z1066 85),(R u124 (R u108 Z2259 108) 124),Z3579,Z4152⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1461 21),Z2639,Z3879⟩,⟨Z528,(R u36 Z1728 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3968⟩,⟨(R u21 (R u1 Z842 1) 21),(R u56 (R u36 Z2017 36) 56),(R u124 Z3302 124),(R Z4059 u91 91)⟩,⟨(R u85 Z1106 85),Z2372,Z3668,(R u85 Z1106 85)⟩⟩,⟨⟨Z402,(R u96 Z1527 96),(R (R Z2696 u100 100) u120 120),Z3905⟩,⟨(R u28 Z571 28),(R u36 Z1819 36),(R u124 (R u108 Z3084 108) 124),Z3995⟩,⟨Z925,(R u57 Z2080 57),Z3339,Z4099⟩,⟨(R u85 Z1166 85),Z2392,Z3737,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
