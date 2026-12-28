import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (lf 1532077) (lf 1712209) (lf 140203773255855)) (node (node (lf 112710479126669) (lf 117658348077086) (lf 112710479126669) (lf 112710479126669)) (lf 16174686377) (lf 2040009) (lf 25233924200)) (node (node (lf 14429708439) (lf 136354475212896) (lf 14429708439) (lf 14429708439)) (lf 12684992669) (lf 17248821471) (lf 17249018097)) (node (lf 1297089471455658000) (lf 963883583378350214) (lf 62129453998121) (lf 3309885))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 132505178595473) (lf 141303419347121)) (node (node (lf 927837190414786694) (lf 136350717116456) (lf 927837190414786694) (lf 927837190414786694)) (lf 11363464596172608782372) (lf 139103322218701) (lf 16980599003)) (node (node (lf 120407194820755) (lf 139654620758136) (lf 120407194820755) (lf 120407194820755)) (lf 17114325167) (lf 13134568226422339960868) (lf 3514795)) (node (lf 125906229502117) (lf 14027399305) (lf 136905372803241) (lf 3490121))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 981902380739747986) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 1835104) (lf 10403111059) (lf 10403111059)) (lf 8254890043) (lf 69825498701911) (lf 9445872513900345000124)) (node (lf 121506572181645) (lf 55530505183301) (lf 13208364209916567371814) (lf 3211553)) (node (lf 127005338427527) (lf 14027432133) (lf 139104396091621) (lf 3424599))) (node (node (node (lf 13490004103) (lf 1277980) (lf 13490004103) (lf 13490004103)) (lf 26941055115281) (lf 14967038163) (lf 16980582645)) (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860061) (lf 140202699612319) (lf 9445881521099197104318)) (node (lf 34636696838159) (lf 1026937276964839556) (lf 66527500755045) (lf 3326251)) (node (lf 97318121824421) (lf 7449731143) (lf 69826572574799) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 53331750412305) (lf 62129856946257)) (node (node (lf 25840603766799) (lf 131951999451166) (lf 25840603766799) (lf 25840603766799)) (lf 3959857203) (lf 8255135771) (lf 206716307046456)) (node (node (lf 1237141) (lf 131956697071716) (lf 1237141) (lf 1237141)) (lf 139100905971885) (lf 1859683) (lf 3162371)) (node (lf 29139809902597) (lf 40136939708425) (lf 128108608659657) (lf 3326271))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 8855446076609906966728) (lf 9445818464107210014928)) (node (node (lf 82208726765350394861289480) (lf 116560312827956) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11363464596172608667668) (lf 139103053717661) (lf 1144052860663316666)) (node (lf 981886983952621714) (lf 1144019321196232862) (lf 9003074085041039229124) (lf 3244301)) (node (lf 1026915284316102788) (lf 745549) (lf 9150666052579047833768) (lf 3293515))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 1531270608053633044) (lf 2007251)) (node (node (lf 46731190509587) (lf 2031736) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550665754) (lf 69825498701855) (lf 2089087)) (node (lf 990895282651873420) (lf 55531042021381) (lf 128108608413863) (lf 3227941)) (node (lf 26940786663461) (lf 14832738501) (lf 139104396091565) (lf 3391835))) (node (node (node (lf 13490004101) (lf 123155772080156) (lf 13490004101) (lf 13490004101)) (lf 11879702697) (lf 14967038103) (lf 16980549845)) (node (node (lf 12147925125) (lf 131955623329876) (lf 12147925125) (lf 12147925125)) (lf 68723570745373) (lf 140202699514015) (lf 141304359002353)) (node (lf 122608365592731) (lf 56630687899719) (lf 62129454243913) (lf 3178801)) (node (lf 128104447385737) (lf 7449731087) (lf 13503584177088541540430) (lf 3391845)))) (node (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 53331750363153) (lf 13577312605488510992464)) (node (node (lf 96216999387271) (lf 98967321215016) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 14832853147) (lf 8523849851)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705567) (lf 15436906723) (lf 3252619)) (node (lf 10773132750418941878276) (lf 12101532530700077023300) (lf 132506789404841) (lf 3227973))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 82209907429036952849055752) (lf 126455917625396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1098981675319574692) (lf 9298167940976811344028) (lf 1711436586065690684)) (node (lf 33537319477269) (lf 12752224432) (lf 9003074083391570215076) (lf 3227925)) (node (lf 56628003282983) (lf 1794253) (lf 62129722662957) (lf 3375445))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 186922681532436) (lf 2023603)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 12819325083) (lf 52232641437727) (lf 1720444884026638398)) (node (lf 34636831121435) (lf 125907840344261) (lf 9076870068535266394310) (lf 3309863)) (node (lf 26940786647049) (lf 14832738445) (lf 1135039063399366828) (lf 3342687))) (node (node (node (lf 110512261177481) (lf 136349911810076) (lf 110512261177481) (lf 110512261177481)) (lf 16174686383) (lf 1843415) (lf 16443416757)) (node (node (lf 117110136348821) (lf 125358687682646) (lf 117110136348821) (lf 117110136348821)) (lf 12685107357) (lf 1843297) (lf 141304358904033)) (node (lf 999903581552459926) (lf 56630687883271) (lf 57731273269289) (lf 3391797)) (node (lf 1044928033423917192) (lf 16040730831) (lf 140203907735783) (lf 3408231)))) (node (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 101553901350691461298487312) (lf 132507192107241)) (node (node (lf 113811198713999) (lf 123156577386536) (lf 113811198713999) (lf 113811198713999)) (lf 29140480991253) (lf 139103322218715) (lf 8523833403)) (node (node (lf 102815008792731) (lf 136355548954736) (lf 102815008792731) (lf 102815008792731)) (lf 1432213954964602910) (lf 59930162274341) (lf 3350935)) (node (lf 99517145063557) (lf 114912455614661) (lf 132506789388489) (lf 3342663))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 14698586323) (lf 1007667)) (node (node (lf 936845489248256136) (lf 139650057355316) (lf 936845489248256136) (lf 936845489248256136)) (lf 66524279119913) (lf 53332690034775) (lf 139105067180221)) (node (lf 10478020867438799912972) (lf 17181425840) (lf 61029808365639) (lf 3277079)) (node (lf 1324114368627269638) (lf 5436448837) (lf 68726792429613) (lf 3490133))) (node (node (node (lf 40134926016521) (lf 139647641436176) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 1540282755446358086) (lf 1859795)) (node (node (lf 12147925139) (lf 131954818023496) (lf 12147925139) (lf 12147925139)) (lf 9224227824150620029082) (lf 140202833862875) (lf 140203773386943)) (node (lf 52229017165847) (lf 125908377182341) (lf 9076870068535266164902) (lf 3162411)) (node (lf 89464347790445215167578120) (lf 5436465223) (lf 1957999) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 98966650126366) (lf 42333143965709) (lf 42333143965709)) (lf 132503030833321) (lf 1745097) (lf 17114783959)) (node (node (lf 1252017190627065862) (lf 139652339056726) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 139100906021021) (lf 193520556818464) (lf 17249050873)) (node (lf 53328528793629) (lf 127007083520135) (lf 66527500738601) (lf 3359035)) (node (lf 483373) (lf 13893165199) (lf 140203907735727) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (lf 1532079) (lf 53331750412361) (lf 1080995317645164718)) (node (node (lf 774704907479523460) (lf 123155906297886) (lf 774704907479523460) (lf 774704907479523460)) (lf 132503030800529) (lf 1117015867253227720) (lf 206716307046456)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (lf 16980091053) (lf 15101305041) (lf 17249018081)) (node (lf 1351717) (lf 1035941177416278150) (lf 66527500509225) (lf 3326269))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 132506252353741) (lf 141303419314385)) (node (node (lf 927837191354310790) (lf 139649252048936) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363464596172608782356) (lf 139103322218653) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325151) (lf 130307497681061) (lf 3547567)) (node (lf 125905692565637) (lf 15638012041) (lf 132506789159081) (lf 3162443))) (node (node (node (lf 10134610055) (lf 92368640737296) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 1744981) (lf 2023669)) (node (node (lf 7748434236364146507923) (lf 1867876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341787) (lf 53332690001951) (lf 9445872513899808129212)) (node (lf 846763051944411276) (lf 55531042054213) (lf 13208337187768711561254) (lf 3244321)) (node (lf 95668787273862) (lf 14832771277) (lf 132507057823949) (lf 3473751))) (node (node (node (lf 110512261111943) (lf 109961632350236) (lf 110512261111943) (lf 110512261111943)) (lf 62125695672361) (lf 14430134471) (lf 16712114405)) (node (node (lf 10537312389) (lf 123159530176596) (lf 10537312389) (lf 10537312389)) (lf 33538661785629) (lf 140202699579599) (lf 9445881518900173848766)) (node (lf 86440483642843358226989070) (lf 1630279) (lf 57731273498697) (lf 3522861)) (node (lf 92919941079177) (lf 5302181903) (lf 69826572574767) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 53331750395977) (lf 62129856913489)) (node (node (lf 25840603750407) (lf 136350046027806) (lf 25840603750407) (lf 25840603750407)) (lf 3557187603) (lf 12765696389844703002650) (lf 17249018089)) (node (node (lf 1237129) (lf 136354743648356) (lf 1237129) (lf 1237129)) (lf 139100905971869) (lf 6913040483) (lf 3187075)) (node (lf 55528894308389) (lf 57729796874311) (lf 128108608659625) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 8855446076609906933904) (lf 9445818464107210014896)) (node (node (lf 82209907356971112272592904) (lf 117659824472116) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 103915996995749) (lf 139103053652125) (lf 2072701)) (node (lf 1286173) (lf 17248542909) (lf 9003074085041039229092) (lf 3244303)) (node (lf 1026919682631049348) (lf 745551) (lf 9150666052578913616040) (lf 3342667))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 186922681647124) (lf 2007219)) (node (node (lf 46732801122323) (lf 2064508) (lf 46732801122323) (lf 46732801122323)) (lf 12819341499) (lf 69825364451415) (lf 1720444884832075870)) (node (lf 990895282651824268) (lf 11953868503918762827780) (lf 131407143526599) (lf 3309861)) (node (lf 22542605918217) (lf 15906480325) (lf 132507057627309) (lf 3440987))) (node (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (lf 97318524493969) (lf 16577650887) (lf 16980549813)) (node (node (lf 14295408773) (lf 136353669906516) (lf 14295408773) (lf 14295408773)) (lf 11658617006051033448476) (lf 9371954918371161194702) (lf 17249067261)) (node (lf 122606218043535) (lf 47833655336967) (lf 62129454243881) (lf 3244337)) (node (lf 792726454291169416) (lf 100949364644900102929432590) (lf 13503521126143398363182) (lf 3424613)))) (node (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 62127843385361) (lf 13577312605488510992432)) (node (node (lf 113809185431687) (lf 1376296) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 14967070875) (lf 8389615707)) (node (node (lf 50029859676187) (lf 136354877866086) (lf 50029859676187) (lf 50029859676187)) (lf 69823216607263) (lf 1876069) (lf 3260675)) (node (lf 10773348927599370608644) (lf 12101532526851584983048) (lf 136904835915945) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 792713258540826760) (lf 131953475846196) (lf 792713258540826760) (lf 792713258540826760)) (lf 1098981675319574676) (lf 9298167940976811278492) (lf 208915598884924)) (node (lf 33537050976269) (lf 140750240579760) (lf 9003074085041038983332) (lf 3293461)) (node (lf 56627600613383) (lf 1794255) (lf 68727060930637) (lf 3391829))) (node (node (node (lf 40133315338247) (lf 131951059927056) (lf 40133315338247) (lf 40133315338247)) (lf 16040583343) (lf 14832804037) (lf 2056419)) (node (node (lf 46732801122309) (lf 123158724870216) (lf 46732801122309) (lf 46732801122309)) (lf 16845889723) (lf 69825364418591) (lf 141304358887647)) (node (lf 52229017165851) (lf 125907571875973) (lf 9076870068535266394278) (lf 3326247)) (node (lf 31338833158153) (lf 15906480269) (lf 1080994217999302828) (lf 3375457))) (node (node (node (lf 13490266249) (lf 138548935098396) (lf 13490266249) (lf 13490266249)) (lf 132503030849681) (lf 1761481) (lf 17114800375)) (node (node (lf 117110136283269) (lf 131955757547606) (lf 117110136283269) (lf 117110136283269)) (lf 16980091067) (lf 53332689952801) (lf 17249067249)) (node (lf 999903581552459918) (lf 12027736546106405347334) (lf 66528037642341) (lf 3424565)) (node (lf 1044931881915957384) (lf 14027448463) (lf 132507192058063) (lf 3424615)))) (node (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 132505178595529) (lf 132507192107185)) (node (node (lf 96217938911367) (lf 125355600674856) (lf 96217938911367) (lf 96217938911367)) (lf 33538930286629) (lf 139103053766869) (lf 8255135803)) (node (node (lf 120407194837147) (lf 138554572243056) (lf 120407194837147) (lf 120407194837147)) (lf 12819325087) (lf 13134568226422340206660) (lf 3416479)) (node (lf 125906229469349) (lf 13490512009) (lf 132506789388457) (lf 3408201))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (lf 3154436111) (lf 14295916691) (lf 811091)) (node (node (lf 936845489248239752) (lf 1638472) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228358203) (lf 69825498701915) (lf 141304224653533)) (node (lf 103914386186381) (lf 17181409456) (lf 56631493189671) (lf 3244315)) (node (lf 96218610196615) (lf 7315529805) (lf 13429734148748914294828) (lf 3539285))) (node (node (node (lf 9740205138888510980100) (lf 86871887822876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941189333009) (lf 1540282755446358038) (lf 1859763)) (node (node (lf 14295408787) (lf 136352864600136) (lf 14295408787) (lf 14295408787)) (lf 1548349) (lf 140202833862863) (lf 9445881521099734106334)) (node (lf 52231030448159) (lf 954875284611965060) (lf 9076870067985174806694) (lf 3195179)) (node (lf 89464347826474012186542088) (lf 6376005711) (lf 69826572574823) (lf 3490145))) (node (node (node (lf 9887797121271134789636) (lf 1294366) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686289) (lf 2040021) (lf 16577781975)) (node (node (lf 10671546515) (lf 125359358771296) (lf 10671546515) (lf 10671546515)) (lf 12685058221) (lf 1585320401457250336) (lf 141304224686305)) (node (lf 53328528793617) (lf 127008023109831) (lf 57731139051561) (lf 3391803)) (node (lf 483375) (lf 16040845519) (lf 132507191861423) (lf 3342701))))) (node (node (node (node (node (lf 141838207991812) (lf 3375473) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 62127843434569) (lf 1144046262788145326)) (node (node (lf 918828891648401540) (lf 125354929586206) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686353) (lf 1794139) (lf 25233924152)) (node (node (lf 118208171532435) (lf 139653010145376) (lf 118208171532435) (lf 118208171532435)) (lf 16980091037) (lf 17248821469) (lf 17248952545)) (node (lf 29140078370853) (lf 1646665) (lf 132506789404901) (lf 3244351))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 132505178579089) (lf 141303419314353)) (node (node (lf 26939175854089) (lf 1474612) (lf 26939175854089) (lf 26939175854089)) (lf 11363446580124630417428) (lf 139103053717709) (lf 17114816731)) (node (lf 981886983952629915) (lf 140200551866527) (lf 130307766132901) (lf 3383707)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 9150666052579048063176) (lf 3195211))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 46734814781461) (lf 2056437)) (node (node (lf 1220629) (lf 1884262) (lf 1220629) (lf 1220629)) (lf 8254906427) (lf 69825498701903) (lf 9335178535360133824700)) (node (lf 990878240020267148) (lf 46734143692805) (lf 13208364209916567142438) (lf 3293473)) (node (lf 126455515504774) (lf 15906513101) (lf 132507057823917) (lf 3490135))) (node (node (node (lf 9731907717) (lf 116558702215196) (lf 9731907717) (lf 9731907717)) (lf 62125695639569) (lf 14967038151) (lf 16712114357)) (node (node (lf 12147990677) (lf 125358553464916) (lf 12147990677) (lf 12147990677)) (lf 68723570810925) (lf 122609976598687) (lf 9408965512754617893054)) (node (lf 86441664369572614550798350) (lf 47834058006599) (lf 57731273498665) (lf 3440943)) (node (lf 97318121808009) (lf 7449862223) (lf 69826438291535) (lf 3342691)))) (node (node (node (node (lf 9798992004) (lf 3482023) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 62128917192781) (lf 62129722695729)) (node (node (lf 9961593105863934074886) (lf 138549069316126) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1378133375302656018) (lf 14967087323) (lf 1153058410315284712)) (node (node (lf 1220745) (lf 138553766936676) (lf 1220745) (lf 1220745)) (lf 139100905906333) (lf 194620404039779) (lf 3195139)) (node (lf 55528088969221) (lf 57729796874309) (lf 136905372803303) (lf 3547567))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 8855446076609772716176) (lf 8892402629997261095088)) (node (node (lf 82209907429028706310520840) (lf 123157382692916) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 103915996881045) (lf 9298167940976811344076) (lf 68727732019261)) (node (lf 33537319477275) (lf 17248542897) (lf 8707908163813707907236) (lf 3522833)) (node (lf 1368103) (lf 181425459019852) (lf 1941613) (lf 3359055))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 1531270608053633044) (lf 2056439)) (node (node (lf 29139004465157) (lf 2080894) (lf 29139004465157) (lf 29139004465157)) (lf 12685107355) (lf 52232909938719) (lf 1720444884832075838)) (node (lf 1302559) (lf 11953940561512800755716) (lf 127008828350631) (lf 3211559)) (node (lf 26940786663433) (lf 13758931085) (lf 139104127590605) (lf 3211615))) (node (node (node (lf 11342585993) (lf 126454307012636) (lf 11342585993) (lf 11342585993)) (lf 132503030849705) (lf 9076798001593970114710) (lf 16443547861)) (node (node (lf 14295670933) (lf 138552693194836) (lf 14295670933) (lf 14295670933)) (lf 11658900734477227884572) (lf 8265145767599913156766) (lf 141304358969585)) (node (lf 855771350710796430) (lf 56629748359175) (lf 66527500755017) (lf 3309875)) (node (lf 1044931881915957412) (lf 14027448519) (lf 13503584177088541343790) (lf 3457381)))) (node (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 62128917192721) (lf 13577312605488242360368)) (node (node (lf 96217938927759) (lf 109962437656616) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 16846119067) (lf 8389615675)) (node (node (lf 10404369013426366930962) (lf 138553901154406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1432213954964701230) (lf 59930162520133) (lf 3293443)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 128108608430249) (lf 3342661))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (lf 3288719375) (lf 6107619411) (lf 1007715)) (node (node (lf 936828446616682632) (lf 136351522422836) (lf 936828446616682632) (lf 936828446616682632)) (lf 1098977826827436180) (lf 9298167940976408625308) (lf 1711436586065690684)) (node (lf 10478020867438799962132) (lf 17181425852) (lf 1892455) (lf 3326229)) (node (lf 56628003266567) (lf 14631420108) (lf 68727060930605) (lf 3424597))) (node (node (node (lf 40134925950983) (lf 136349106503696) (lf 40134925950983) (lf 40134925950983)) (lf 16040452239) (lf 9003002017000365523092) (lf 2056403)) (node (node (lf 10182836931262867980292) (lf 125357748158536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824091) (lf 105785658228184424664121374) (lf 141304358887615)) (node (lf 18144022421519) (lf 125908377247941) (lf 8781695141208057757862) (lf 3457321)) (node (lf 57728186064937) (lf 8707854109071898083468) (lf 1135039063399170220) (lf 3408225))) (node (node (node (lf 7379454313395251101828) (lf 139648446742556) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686313) (lf 2040023) (lf 16712130791)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (lf 103916399665309) (lf 193520556818512) (lf 17249067233)) (node (lf 999903581552427150) (lf 12027736550504854511622) (lf 62129454227529) (lf 3506485)) (node (lf 1044931881915941000) (lf 14966972615) (lf 132507192058031) (lf 3457383)))) (node (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 114912858284177) (lf 141303419363505)) (node (node (lf 113810124955783) (lf 126455112319016) (lf 113810124955783) (lf 113810124955783)) (lf 33538930286613) (lf 121510733455517) (lf 13946306041455445753914)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (lf 17114325179) (lf 13134568226422340206628) (lf 3449251)) (node (lf 125905424130181) (lf 15638012101) (lf 136904835899561) (lf 3424585))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 14698602707) (lf 811059)) (node (node (lf 1543675923) (lf 1736788) (lf 1543675923) (lf 1543675923)) (lf 4094124083) (lf 53332690034719) (lf 9445872513900345131228)) (node (lf 121508719730843) (lf 1613893) (lf 61029808136231) (lf 3522845)) (node (lf 127005338443943) (lf 7315497029) (lf 13429788193594314162220) (lf 3359063))) (node (node (node (lf 9731907719) (lf 92369446043676) (lf 9731907719) (lf 9731907719)) (lf 62125695688745) (lf 1540278906820018198) (lf 1728691)) (node (node (lf 99516339626131) (lf 138551887888456) (lf 99516339626131) (lf 99516339626131)) (lf 33539064504349) (lf 140202699612375) (lf 9445881521099734106302)) (node (lf 17044242358287) (lf 1026932878649892996) (lf 1908841) (lf 3244331)) (node (lf 89464347826477860678582280) (lf 7449747535) (lf 62129856897103) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (lf 16174686381) (lf 1843401) (lf 1144050661371723990)) (node (node (lf 14429642899) (lf 126458870415456) (lf 14429642899) (lf 14429642899)) (lf 12685058205) (lf 1585320401457250336) (lf 17249050865)) (node (lf 53328528777233) (lf 118211393151111) (lf 66528037642313) (lf 3178813)) (node (lf 163831125229612) (lf 14966972559) (lf 140203773452495) (lf 3244399))))) (node (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 62128917192783) (lf 1974385)) (node (node (lf 918828892453707908) (lf 126454441230366) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855234388183685070992) (lf 8255168603) (lf 206716307046456)) (node (node (lf 963857191810515078) (lf 126459138850916) (lf 963857191810515078) (lf 963857191810515078)) (lf 103915996946589) (lf 1153045214564942032) (lf 9482770506747171700960)) (node (lf 55528357437477) (lf 44535120453701) (lf 136904835916005) (lf 3277119))) (node (node (node (lf 13221666949) (lf 3342715) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 132506252353737) (lf 141303419117745)) (node (node (lf 26940249612297) (lf 109963242962996) (lf 26940249612297) (lf 26940249612297)) (lf 11363464594523139899412) (lf 121510330736797) (lf 17114816699)) (node (lf 981886983818403986) (lf 140200551768223) (lf 130307497435301) (lf 3178761)) (node (lf 810742502202318980) (lf 647245) (lf 8855486620552901755048) (lf 3244363))) (node (node (node (lf 13355835527) (lf 1179664) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 186922681647172) (lf 2007267)) (node (node (lf 29139004465171) (lf 1966192) (lf 29139004465171) (lf 29139004465171)) (lf 8254873627) (lf 53332689936415) (lf 9445872510601273245884)) (node (lf 990895282651873428) (lf 55531042086981) (lf 131407277777123) (lf 3326241)) (node (lf 1384489) (lf 14027432077) (lf 139104396091597) (lf 3359067))) (node (node (node (lf 11342520453) (lf 117658213859356) (lf 11342520453) (lf 11342520453)) (lf 11216124826914795126800) (lf 16577716439) (lf 16980549861)) (node (node (lf 14295474325) (lf 126458065109076) (lf 14295474325) (lf 14295474325)) (lf 68723570810909) (lf 140202699579551) (lf 141304359002361)) (node (lf 122606218076311) (lf 56630151028807) (lf 66528037642343) (lf 3522863)) (node (lf 128104984289445) (lf 6375989263) (lf 69826438291503) (lf 3375461)))) (node (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 62128917192777) (lf 62129722499121)) (node (node (lf 87420906365063) (lf 139648580960286) (lf 87420906365063) (lf 87420906365063)) (lf 12550840499) (lf 16846135515) (lf 2056315)) (node (node (lf 10067542152) (lf 139653278580836) (lf 10067542152) (lf 10067542152)) (lf 1564735) (lf 15504023779) (lf 3227907)) (node (lf 55528894341157) (lf 44535120437257) (lf 132506789404873) (lf 3178821))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 82209907429036952849072140) (lf 125356405981236) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 846776247694688404) (lf 8265136760400524181660) (lf 208915598884972)) (node (lf 33537051025429) (lf 17248526513) (lf 9003056068993060733092) (lf 3178773)) (node (lf 25841275035655) (lf 1695949) (lf 68727060930661) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 125353990062096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 1531270608053633044) (lf 2023651)) (node (node (lf 46731190509573) (lf 116561655005256) (lf 46731190509573) (lf 46731190509573)) (lf 16845873339) (lf 69825364418639) (lf 1720444884831944766)) (node (lf 18144022454295) (lf 11953940565911115702276) (lf 131407143297191) (lf 3227943)) (node (lf 31339370061861) (lf 15906611405) (lf 139104127590573) (lf 3318163))) (node (node (node (lf 13490069641) (lf 131951865233436) (lf 13490069641) (lf 13490069641)) (lf 11879702673) (lf 1761493) (lf 16443547829)) (node (node (lf 99516339626117) (lf 139652204838996) (lf 99516339626117) (lf 99516339626117)) (lf 12685107381) (lf 9371954918371161129118) (lf 17249067257)) (node (lf 999886538786652302) (lf 56630687948871) (lf 66527500754985) (lf 3326259)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 13503584176538181550126) (lf 3359079)))) (node (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (lf 90673421238059478307602444) (lf 101553901283135817486237712) (lf 13577312604388730732592)) (node (node (lf 113810124972175) (lf 117659019165736) (lf 113810124972175) (lf 113810124972175)) (lf 33538661834773) (lf 9224371956933029675162) (lf 8523833435)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 1432213954964701214) (lf 55531981545509) (lf 3326211)) (node (lf 125905692598437) (lf 12101532530700077006856) (lf 136905372803301) (lf 3227975))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 5839151123) (lf 1007699)) (node (node (lf 936845489248256140) (lf 138550545711156) (lf 936845489248256140) (lf 936845489248256140)) (lf 1098981675319459988) (lf 1826911) (lf 208915598770236)) (node (lf 10478020867438799962124) (lf 140750240579760) (lf 61029942616135) (lf 3211543)) (node (lf 1324083581899038726) (lf 1679437) (lf 68726792429645) (lf 3473749))) (node (node (node (lf 40134925950981) (lf 138548129792016) (lf 40134925950981) (lf 40134925950981)) (lf 8781505959783715618958) (lf 1761367) (lf 2056371)) (node (node (lf 10537312403) (lf 126457259802696) (lf 10537312403) (lf 10537312403)) (lf 16845856923) (lf 105785658223678075989245982) (lf 141304358756543)) (node (lf 34636831121431) (lf 117111747289221) (lf 9076843046387410583718) (lf 3522857)) (node (lf 89464347826477860678582308) (lf 1695823) (lf 1135037413527748780) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 92369580261406) (lf 24740957921293) (lf 24740957921293)) (lf 97318390276241) (lf 1843413) (lf 17114783975)) (node (node (lf 47830836371463) (lf 138552827412566) (lf 47830836371463) (lf 47830836371463)) (lf 139100906021045) (lf 1585320401457250336) (lf 141304224751857)) (node (lf 18144022470673) (lf 127007486189767) (lf 66527500738633) (lf 3522869)) (node (lf 385069) (lf 16040714439) (lf 140203907735759) (lf 3178861)))) (node (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 132506252353743) (lf 132507057856689)) (node (node (lf 113811198828687) (lf 131952670539816) (lf 113811198828687) (lf 113811198828687)) (lf 33538661720085) (lf 139103053766813) (lf 17114833147)) (node (node (lf 102815008776339) (lf 138555109113976) (lf 102815008776339) (lf 102815008776339)) (lf 12819226783) (lf 13134550210374361710628) (lf 3482023)) (node (lf 99517413499013) (lf 13490495625) (lf 128108474212521) (lf 3457353))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 14430134419) (lf 679987)) (node (node (lf 3422724115) (lf 1753174) (lf 3422724115) (lf 3422724115)) (lf 4094124059) (lf 53332690001999) (lf 9445872513900345131196)) (node (lf 103914386137229) (lf 46734412161093) (lf 13208364209916567371846) (lf 3522847)) (node (lf 127004935774343) (lf 5167947789) (lf 13429788191944442740780) (lf 3408215))) (node (node (node (lf 11342520455) (lf 98966515908636) (lf 11342520455) (lf 11342520455)) (lf 62125695688721) (lf 1540282755446259734) (lf 9224480056518695862450)) (node (node (lf 117108525670547) (lf 139651399532616) (lf 117108525670547) (lf 117108525670547)) (lf 68723570860085) (lf 122610245099679) (lf 9445881521099733975230)) (node (lf 34636696870935) (lf 1026937276696404100) (lf 62129454243941) (lf 3309867)) (node (lf 89464347826477860678565896) (lf 6375989319) (lf 62129856897071) (lf 3162467))) (node (node (node (lf 95118293082253) (lf 116558836432926) (lf 95118293082253) (lf 95118293082253)) (lf 11879653521) (lf 2040033) (lf 2039929)) (node (node (lf 10671546503) (lf 131956428636256) (lf 10671546503) (lf 10671546503)) (lf 16980091061) (lf 193520556703776) (lf 17249050849)) (node (lf 1297054836638056464) (lf 127008023044231) (lf 66528037642281) (lf 3244349)) (node (lf 1433773) (lf 16040714383) (lf 140203773452463) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1162492c36908b1 0x231a493c36f097e 0xada494c8c50ace 0x664157c2af0c96) (w 0x1a4436740ef81de 0x24b6217845a9257 0x24be11082230285 0x24c63578637088d)) (q (w 0x1c7438f882f0f6e 0x15d429087eb0fda 0x812499c5af0686 0x1b3a18ec31d0642) (w 0x16541d249358c6e 0x24de41687e8874b 0x1b0a49cc3cd0109 0xaca361c6c70c8a))) (q (q (w 0x20dc3de46c785fa 0x24f6416882a9277 0x2506357893f8faa 0x191c299494389f2) (w 0x954050452d8a5a 0x25162ed86cc8a67 0x1af24a3c63f08b5 0x112a4a4c6690d3e)) (q (w 0x3a4006494b885e 0x20dc41a494d81b2 0x324a8c829129f 0x201a4a9c0fb01fe) (w 0x18443578955927a 0x22dc2e088ae92af 0x193435e49599166 0xc6c18f820492b7)))) (q (q (q (w 0x257e285853e92bb 0x258623d8481119d 0x258446d847911d5 0x120423f88d292c7) (w 0x240423e88da92cb 0x20dc40a496592ca 0x1bac3604967906a 0x20dc3d849698d3e)) (q (w 0x1126224896b8f7a 0x5b24b6c8250f49 0x19ac4b4496f8646 0x20dc3e9497185fe) (w 0x19024bac83512e7 0x1f0a407c725101e 0x147a4bbc7f5101a 0x20b43d949798c76))) (q (q (w 0x1ef24bec7d512f7 0x25fe22c897392e6 0x1ed23edc7dd0fb5 0x18dc36547b59036) (w 0x24124c1c4591303 0x220a4c2c8df08fa 0x1afa4c3c87d08fa 0x65410249898d3e)) (q (w 0x263623c88bc9317 0x1cdc07c498f9176 0x264632882b28e6f 0x22d24c9c2750409) (w 0xcea45ac8a70902 0x11f443449958502 0x3b4453499790c6 0x20dc4024999919e))))) (q (q (q (q (w 0x229407688bc900b 0x26762e086c29337 0xeb43af87cf0f51 0x17e4102499f83fa) (w 0xaca4d0c2f30606 0x269607089a38522 0xf8e1f183e91305 0xaba1f4c2810665)) (q (w 0x17e43154983832a 0xce24d4c5c1134f 0x1c643b049ab8646 0xc74199476183fa) (w 0x26be31e851e935b 0x26c6185866b0d81 0xed24d9c6a30409 0x8124dac49d094e))) (q (q (w 0x20b43b849b78432 0x12ac2e386c29373 0x11cc24088f49377 0x236c23a88d0937b) (w 0x20343db49bd937a 0x11344e0c7ed137f 0x25f427f444d8a3e 0x113e31f844e9387)) (q (w 0x1ee24e1c9c308a1 0x1b9c34649c58fba 0xa040fa49c78ce6 0x272e2d686c29393) (w 0x205a4e6c81b1031 0x20dc3f749cf92f6 0x274634b86ce8fdf 0x7f24e9c5c10c55)))) (q (q (q (w 0x201441a475f8ebe 0x6fc0f948058d9a 0x1c7c40e49d58b2a 0x26c625189b08e3f) (w 0x1b6c36f82530c05 0x1a024ecc6a513af 0x6540fa49db939e 0x24d422d49dd84ea)) (q (w 0x1f4c39287bd106a 0x3f400649df89fa 0x254c43f49e18206 0x277e26089de93c7) (w 0x27962d1828103e5 0x23424f3c3050675 0x20ba1bbc37b06ee 0x36c00649e99036))) (q (q (w 0x5f427d40db81d6 0x92c121833081d7 0x38c06b800c89f7 0x27b627d81c293d7) (w 0xa8a4f7c6ef11dd 0x206c3e049f18c7e 0x27d622c883b13e7 0x1c3a4fbc69f0db5)) (q (w 0x143ae89f99026 0x14bc11285d493f7 0xc2410249fd8a52 0x27e43d349ff85ee) (w 0x13d24fcc3ad000a 0x24fc35949419282 0xad2501c4ff1403 0x204c3d34a059316)))))) (q (q (q (q (q (w 0x282631a851c940f 0x1e6a505c4c108b1 0xe44506c7b3105a 0x46c24f8496941f) (w 0xbe418682049423 0xc364ba86ce85f3 0x30a38bc7190e2d 0x18ec28d47198522)) (q (w 0x1c6c3d987e9088e 0x28563ed84f49427 0xcf42944a17907a 0x18243654a19888e) (w 0x20a441d84f50d5e 0x1f04392871d0fa6 0x1f12392c4590f7a 0x3744d147c58fba))) (q (q (w 0xc3c34786ce81bb 0x286e0c581d69347 0x197a50ec6910d5d 0x3442254a1f8d42) (w 0x24fe49f84fe9443 0xcda4bfc97f09f1 0x16bc4634a2385b6 0x172c1da4a259186)) (q (w 0x289e318862b07da 0x18a2514ca0109f1 0x13e2515c631043e 0x119436d4a2d92e6) (w 0x1b8a517c68d0c8a 0x28ac2eb4a3188ca 0x1a9c1024a338c52 0x28de3ee87a0946b)))) (q (q (q (w 0xcec19c830112b9 0x257417883349473 0x13f251dc275040a 0xd0c2234a3d882a) (w 0x2906332868c947f 0x1144521c7b5105d 0x14bc2d6833d0d5e 0x18dc2254a458a56)) (q (w 0x20bc3dc8a478d66 0x1dcc3ba871d0e42 0x1c4438780048e3b 0x23c43318a448e1f) (w 0x282a388c1830316 0x1c86217844b12d6 0x1dce152863f0895 0x1aca3bac11902e1))) (q (q (w 0x16bc46c47b985b6 0xd0c4574a4991aa 0x1d844014a4b914e 0x230c1a188ba949b) (w 0x29461de86ae949f 0x1d5a529c4010c59 0xa4400647578e46 0x295e15980ef14ab)) (q (w 0xe5252cc1bd0409 0x52252dc40f0b02 0x1c8c3bb4a5d8232 0xd241a288d48e47) (w 0x27ee4fd81fc8eef 0x114252fc71d0545 0x15d42078343141e 0x283e46f891d121e))))) (q (q (q (q (w 0x7f2530c40f0721 0x290c225475d8eba 0x1aba532c6af14c7 0x146a533c44b0c6e) (w 0x1e9c1d64a698c6a 0x29ae17782048f4f 0x295c18382f50409 0xacc0cc8a5485eb)) (q (w 0xb3c5024307856e 0x18dc3594a058cae 0x1c6c3d9882b088e 0x29b6406880a94af) (w 0x15d41c847d98fb2 0x46c24b4a6f8686 0x1e6a24bc6a509c2 0x113c1524a71926e))) (q (q (w 0x29ce41687710f66 0x212253ac80d0f3d 0x52a53bc40f082a 0x173c2954a7980fa) (w 0x29f631c86ce94f7 0x1c2638587090009 0x1d52385c11702e1 0x13843724755901a)) (q (w 0xbd617a81c294ff 0x28b62608a2d1415 0x282a540c69f0db9 0x23cc48e8a83885e) (w 0x2a1e264887e950b 0x14ba544c40f11e5 0xa40064a8b86b2 0x2a3e08b8146951b)))) (q (q (q (w 0xa8c548c6390d65 0x1c6e38d87711056 0xdde1bd8a8906ed 0x13f23b8c40f11bd) (w 0x228a544c45f12e6 0x1a32549c8970982 0x3443904a958df2 0x2a6607a810e952f)) (q (w 0x2a5254dc06d0171 0x2a7646585490cea 0x2a7654e86611195 0x297a54fc7011239) (w 0x28a252fc2e701a2 0x1aba550c2e702f2 0x11d445f4aa38b5e 0x17aa553c4c1154b))) (q (q (w 0xf7411f8a4d949a 0x24ac10a860905be 0x1abc35984f50d96 0x206c41487d31076) (w 0x2a0c3de87c1106e 0x12041c047c18d22 0x2a9c3e08aa49553 0x2a9e54e83630a6a)) (q (w 0x2a9c555c47b1179 0xb5c16a865e954f 0x1f0626087c085ab 0x43a556c97309e9) (w 0x296c06280f500a2 0x1ef43ce894b08be 0x20b441b881b0f66 0x13d43ea87d30fae))))))) (q (q (q (q (q (q (w 0x2a9c4664aaf881e 0xeb44b687cc954f 0x1bbc55344d789ae 0x5cc07d812692db) (w 0x20cc5514aa782ea 0x1a4426087249563 0x1bbc38088b91166 0xd8c45588a9085e)) (q (w 0x11ec23a896d153a 0x237c5248a1c8e4b 0x13d419e840f13fa 0x20a43d887d3088e) (w 0x23324b6c6070d56 0x25b441b87bd1416 0xc1c0e1496d885e 0x2ace026824b0656))) (q (q (w 0x49c17e84fb05e9 0x5d407d844105aa 0x130c4478ab302e6 0x11ec1b1896d0982) (w 0xecc1d78665129a 0x12041c083f907ea 0xc1c4f642f5809a 0x20dc41486b305b6)) (q (w 0x2a7c3488a0b0f7a 0x25341b1842f05ea 0x29aa17ac665009a 0xbd445f430785f6) (w 0x19d42a487250a9a 0x22f43778a9d08ea 0x24cc47842f588f6 0x2a6a220c9bd11e6)))) (q (q (q (w 0x5cc43f47258506 0x219426086911542 0x22a645488e111de 0x26f41bb8a6f11e1) (w 0x1e6c3df8a851506 0x1a44359882b105a 0x344507437786c6 0x20ae1bb88b910ea)) (q (w 0xbc416582cd1152 0xb6c1fc83f506c6 0x20ae1b1882a9153 0x1304348817d1451) (w 0x238447788651096 0x86c0fa806d1056 0x22a410283010442 0x28ec19448a985b6))) (q (q (w 0x51c19d833505a2 0x1a444a0496d93d6 0x23a4260840f0b5e 0x238446788e511de) (w 0x1c840988a2c91c3 0xb9c45588b9085e 0x21d43e088669283 0x2384415894110be)) (q (w 0x1b6c51988a912da 0xecc1fa83ed095a 0x11d42408381075e 0x11ec34686450cc6) (w 0x19fc29a81c31482 0x152402683630cea 0x2a7435584f10a9e 0x2abc448482b85ea))))) (q (q (q (q (w 0x13043e088b51166 0x225c14f87109153 0xddc45488ab0882 0xd8c33f85350d22) (w 0x62c499437788ea 0x237c487891d1146 0xdde24083771172 0x28c437183f51551)) (q (w 0x198c33283768883 0xe041f686310d1a 0x2aac33a84750902 0x6f4026824b0882) (w 0x153c17a882b0486 0x2a7433a85490a9a 0xdde23f890485eb 0x120436d83f50701))) (q (q (w 0xddc3468a2f0c8a 0x153c2a48675009a 0x1c0c482444185ea 0x1f9a2a4c44105ea) (w 0x1bbc2a4454d906e 0x18f428e44418882 0x18aa152c2a50a93 0x28a2a7c631078a)) (q (w 0x8640d44711849a 0x1a4451286b08fcf 0x20ae16d82ff1196 0x940d482190675) (w 0x201430948978566 0x22a631d853e900b 0xce419a826f060d 0x1afc29282b09157)))) (q (q (q (w 0x2574269887a8a4b 0xcd42e7831c916b 0x1a7c17f86bf11c3 0x195c10c82b09283) (w 0xe524b6c21f0d7e 0x176c36549bd8826 0x444089899e93db 0x283e33288a48227)) (q (w 0xcd4124821b050d 0x28341cb4a2f8672 0x1fae4f487ea9463 0x8641574a338d62) (w 0x25ac2254a3b8676 0xc041024a6b925a 0x298c3594a8585e2 0xac254dc69114c7))) (q (q (w 0x2a76100828f0352 0xaba44bc8970561 0xfdc3024a9f8306 0x17942f3899e87ef) (w 0x2abe31d85429553 0x1172559c81b1011 0x10bc1b4894b12d6 0x2ade1388338956b)) (q (w 0x257255cc9c10a35 0x2aee19a833b04fa 0x1ac23fac80d0fe9 0x20343f64abd8b5e) (w 0x203607282ae8fdb 0x1e7255fc04b0ab5 0x74c1cb4ac19566 0x206c3f4879d0a42)))))) (q (q (q (q (q (w 0x185c4038809105a 0x2574121833883a7 0x25723cec2fb060e 0x202619a833b04f6) (w 0x2574137809504ad 0x202417d83070f3a 0xc1c13d833a8f3b 0x2b0e4558321063a)) (q (w 0x174c562c21f0675 0x27a64f48818958f 0x2b2e3408ac98d66 0x24ec40a4acd8d22) (w 0xda4340845f159f 0x259e4b3868095a3 0x2b4e3408acf08b5 0x46416c4ad5885e))) (q (q (w 0x2b664b3892a95af 0x6600c801b055d 0x112a56dc119028d 0x2b7e3408add939e) (w 0x22fc570c42f0afe 0x31446488bd118e 0xfc087847708e2 0xcd438281c30092)) (q (w 0x2b32571c1c709f6 0xb6c46388cd0afe 0x1bd446482ff1196 0x90c1834ae58e0a) (w 0x2b8e5718ae50672 0x2b962c1856f11ad 0x2b9e087803f0385 0x2ba612580490385)))) (q (q (q (w 0x2b863828ae1118d 0x1afa575c9db1295 0x160c5754aed8b82 0x11c423e88bf1176) (w 0xa5457380c51336 0x2b9e0e38ae90496 0x2ba647485db11cd 0x2322577c4d315b1)) (q (w 0x22fa571cae315ce 0x11dc23888bd085e 0x147c2a687bc95cf 0x142c1b4834308ba) (w 0x86406282ae8a9b 0xc7417d833b15d6 0x68415b47bd8dea 0x112c22380c5149e))) (q (q (w 0x21ec416895d0f66 0xb6c34084d3102e 0x1ef44668acd15b2 0x11dc45e847d061e) (w 0xed404980b48f67 0x12642818087050e 0x4344a685cd0b82 0x225c35f86c101d2)) (q (w 0x81414782d30566 0xbfc19d824512da 0x24e3d988cb0dfe 0x26da24cc6ff1361) (w 0x88c45a4503848a 0x1414466814b15b2 0x232c281833b0dea 0xadc32b828f0932))))) (q (q (q (q (w 0x24c17e80e50566 0x11f40e388bb0b06 0xa3c2814093861e 0x126619d82b3056e) (w 0x43a282c0931191 0x156c1c080410096 0x1b74371865309b6 0x1ece23e84710cee)) (q (w 0x26da44bc0c515c1 0x225c15982b7051e 0xe5215bc307066a 0x207c1b187dd0f42) (w 0x194432d86810ab6 0x2b3446648b58566 0xcbc46587b31363 0x22ec45a82db05fe))) (q (q (w 0x26fc22547b388fa 0x13c1b183950f3e 0x314084810d129a 0x231c02c84130f66) (w 0x9241238271108e 0x11dc45e82b704de 0x42623e88bb0b06 0xbfc37a89b11195)) (q (w 0x436198833905b6 0x232445d85830212 0x2b8c573847d0a0a 0x141640f86808213) (w 0x104c1ca87a10fba 0x9c442388c700b2 0xda408682b704de 0x24c45e88bb118a)))) (q (q (q (w 0x232423e847715ca 0x11c445f8ae70212 0xade16d8acc8213 0x16a23cfc47f0211) (w 0x11fc46447a18ab6 0x20ac54f85208f67 0x206c416882f0fd2 0x225c4618a25149e)) (q (w 0x22fc3378819102e 0x11f40848681117a 0x15fc23f847708e2 0x1bd44668705118e) (w 0x196c15847dd8f66 0x104c1cb47e98c8e 0x191c32d82b49057 0x22d61248338912f))) (q (q (w 0x124d8c3cf0bad 0x1dc08947178e2e 0x1de0bb81350272 0x143c2c2867b0aad) (w 0x4d602c83968227 0xb6c4dbc30f0669 0xce41388306937f 0x9240864ae1866a)) (q (w 0x2b3446687bd0dba 0x11dc45e82db060e 0x21ea3dec471117e 0xc744ae88cd15de) (w 0x104c0e94ae3861e 0x9ec4638a25108e 0xcd419d8ae304fa 0x160c4618a4f0f7a)))))))) (q (q (q (q (q (q (q (w 0x22ec32186450cde 0x11f408488bd117e 0x1f743d9847708e2 0x19ac465410988fe) (w 0x2422084c1090f3e 0x1aca0e9c57f0af2 0x1e7e41a88371052 0x23223dec3690a89)) (q (w 0x1fb429047dd8e06 0x1c143408a25103a 0x293c57182fb0676 0x19ac33788cb1186) (w 0x22f445f842f0126 0x11dc238847d021a 0x9640e781d50f66 0x2b041ca40938212))) (q (q (w 0x42620985db0c2a 0x1a02086c50b0a81 0x20620e7c80b0e3e 0x1c08341d59566) (w 0xb6c54f40098012 0x1ece2ec86e48e3f 0xda4405c50b0a85 0x20d651a86dc9033)) (q (w 0x1fca54fc95d0671 0x92451a47f39036 0xc0c17982049037 0x2b0628785509567) (w 0x26f2535c42f14d5 0x1e3439f49bd80b2 0x229415c88c88e7f 0x2b9e1288ab295c7)))) (q (q (q (w 0x24e049847f15c5 0x28d2577c3010639 0x2bc637186df0bf2 0x281e1d68a070f21) (w 0x16bc2d98af3869a 0x160c2bf88d895eb 0xbec13e833a95ef 0x2bee329853095f3)) (q (w 0x126419a4afd8d7a 0x1934371449985fe 0xd0c48646e18dc2 0xa4408346e391ba) (w 0x2c06269892a95ff 0x2c0e01082230351 0x24e2299c3ff0a65 0x11438849398046))) (q (q (w 0x1b1e07286c6808b 0x29ea388c06313a9 0x19b454549d58cce 0x20662b1881894f7) (w 0x25b2545c66715f9 0x1914502496d8612 0xf8e26783e2940b 0x4224a0c6671281)) (q (w 0x1c5400241098ad2 0x1c3638680048e2b 0x7f2002c7130009 0x1d6c0fe47138eb2) (w 0x85e3b1821683fb 0x9023acc7650481 0x1db414642418ece 0xa363b7828c8eb7))))) (q (q (q (q (w 0xb223b1c7790591 0x1e8c1d642c98ef6 0x1d9e3d283ac8ecb 0xeb23b6c7a90759) (w 0x1eb41f543ad8f56 0x1dbe3e3848a87d7 0x122a3bcc7c90915 0x1f84286448b8f96)) (q (w 0x1e8e3f2850c8ef7 0x14323d2c7e30a19 0x2044320450d8fbe 0x1a76413869c8c83) (w 0xfaa3b1c8370ec5 0x20dc3b743eb906e 0xb2641682c88edf 0x19023bcc82d0ef1))) (q (q (w 0x1e3439e4641905a 0x1cb63c6872c8e7b 0x90210bc78d042d 0x208c38942418f1a) (w 0x1d9641187648e27 0x1c32286c8230a19 0x20940fe470d904a 0x1d9e412876683fb)) (q (w 0x1d22398c8130e61 0x204c3a747499026 0x1e3640987908e9f 0x1dea3c8c8130f2d) (w 0x1ffc002477b9026 0x1cce3e78732800b 0x1e4a3a2c7cf0e89 0x1f3c38a47938f9e)))) (q (q (q (w 0x1db63e7876c8e2b 0x1d4a3c4c78b0f11 0x1e2c39a47538f16 0x1e0e3c587828e6b) (w 0xa323a3c78b0e8d 0x19ac4b6428d8f16 0x1e5e2b68ad08f17 0x15323d4c6eb1281)) (q (w 0x62c152454d8ac6 0x1adc2d68530854b 0x1eb60c585208f57 0x1f1e0c589af0541) (w 0x1f262c1857911a9 0x1f1e4dc89370f8d 0x1f2e2e982290d81 0x1f3e0cd82910569))) (q (q (w 0x1f7e45383691161 0x1f862c885f10c55 0x117c21b836b0e1d 0x176c458443788b6) (w 0xd0c46f47e39166 0x66415a47e5921e 0x243c2b9891c8fff 0x230c2b988c69023)) (q (w 0x237c2bb890e9027 0x22142bb887c9047 0x15cc2be88d4904b 0x230c2bb88ba904f) (w 0x23942bb88ce905b 0x15842b98910906f 0x1f2e3e586bc9283 0x104c34081d50c2d)))))) (q (q (q (q (q (w 0x86c40d41d58afa 0x25b619e84549037 0x26be12282510165 0xa3c568c0250561) (w 0x9141028a9d953a 0x126419d83350f16 0xabc581814a95fb 0x147431a86ae960b)) (q (w 0x27e2583c937127a 0xe5a584c4330862 0x60c28f4b0b881e 0x111c062863b055e) (w 0x8942e94b0d88a2 0x25ec49b8b0c961f 0x2c3e1e78b0e961b 0x194435f86c10562))) (q (q (w 0x12dc2364b118c9a 0x25ec22782a29627 0x87c4d942a39372 0x27ea227c6c30d82) (w 0x1b7a4d9c1b10366 0x19ac57e49fb8d3e 0x2a741594afd85fe 0x9bc1024a9d851e)) (q (w 0xc3c1984b1584f6 0x274625d89d0962f 0x2c66203840d0759 0x284258dc4bd09f1) (w 0x137e35084df087a 0x28463b687f90b7d 0x12ec4e8897509f1 0x1d563aa881c963b)))) (q (q (q (w 0x27ea58fc4bb09f1 0x7ec18c4b218cf2 0xc8c43d4317862e 0xf3c2e94319919a) (w 0x24d42254b238d7e 0x1f543e9897b129e 0x14544074b2589f2 0x139c1918b20964f)) (q (w 0xf3c3604b298dd6 0x2cb637589fa9657 0x13fa597c323066d 0xc443674b31881a) (w 0x2cce1f286108623 0xbaa59ac5db0c21 0xb043bec7130efa 0x2ce62d78b06966f))) (q (q (w 0x2cde35b8b370d5d 0x1aca59dc30f066d 0x2cfe1708b3d8d2a 0x1b325a0c6790dc9) (w 0x26225a1c233046e 0xc745904b458dd6 0x2d1e37e8b450b92 0x2d263b287f70b79)) (q (w 0x1da25a5c6f3165d 0x14823b4c2670e26 0x1d943d745218026 0x16f220bc4170f5f) (w 0x1c5c3ca4b4d841a 0x27da5a7c0130696 0x2d1c4634b518dd2 0x1ba45904b47919a))))) (q (q (q (q (w 0x2d4e10586b69643 0x2d562db83471425 0x4325abc0390a85 0x20725acc2370462) (w 0x1a1c28e8b5b8fda 0xf9429f4b5d8a16 0xbfc17e887296bf 0x2d5e01b8b5696c3)) (q (w 0x2d321a5c3b90695 0x17c43184b638776 0x2d9e285851a96cb 0xed2290c18d0a41) (w 0x2d1c24683cf09c6 0x19ac17f89691312 0x231a5a3c8cb119a 0x2dae4658b698dfa))) (q (q (w 0x24725b6c7610ff5 0x248a5b7c6eb0dfa 0x2dbe5b7891b0de6 0x21ea5b8c5f10dc1) (w 0xf743654b7389ce 0x1ac25bac4c509fa 0x23325bbc5b90416 0x100c1ca4b7396e6)) (q (w 0x16e45048b7696f3 0x2dee2e481a896ef 0x77a5a9c20d16a5 0xa1442347558eaa) (w 0x1ff42f54b7d918e 0x2e0634c86cc96ff 0x19ac18485c91311 0xee41dd89308613)))) (q (q (q (w 0x2bc413e83369707 0x16ea5c2c6f30646 0x8545c3c76d0ff2 0x2e2e34986b29713) (w 0x12ae255849f0769 0x2e36379831d15e1 0x9f4138831d1069 0x1fac28d48358de6)) (q (w 0x163c2f8854e971f 0x2e4637985f1106a 0x1afa167c2cf1539 0x1a445144b938d46) (w 0x1db25cbc4c9172b 0x1e9a5ccc4c50976 0x26225cdc4c50976 0x12941da4b9d8dce))) (q (q (w 0x22ac1298306973f 0x8123cec8090f3a 0xc725d0c27d04e2 0x195c15a43098612) (w 0x2e961b1846c9747 0x2e9e58682db14ad 0x146a5d4c5af1425 0x1a4c3574bab926e)) (q (w 0x154412781c2975b 0x25f42254baf8aae 0x2b441594bb189f2 0x2ece5958b9c95a3) (w 0x25d627c89750d95 0x52a5dac6910d95 0x12944a44bb78102 0x25405b45c78b8e))))))) (q (q (q (q (q (q (w 0xac2139c2731773 0x194435f8ad116f6 0xfc43024b7b8c9a 0x1ee634787b887e3) (w 0x146a5afc36716bd 0x1fe25ddc3410b6e 0x2ef62dd834d0f26 0x25ec2db83471261)) (q (w 0xf6429f4bbf927a 0x131c27e4bc187ba 0x1b942ec85409787 0x1fbc359868f0c6a) (w 0x1a0440b8815127a 0x2b2e31b8aca978b 0x2f1e3eb89cd0d01 0x11042a94bc989f2))) (q (q (w 0x110633986c90aa2 0x12c25e5c0c10251 0x207a258c4b50762 0x2f3627c84b58fb6) (w 0x2dc05c8017010d 0x5bc12880a0802f 0x50404340a182e2 0x2e410e801f07a2)) (q (w 0x1a44402401f816a 0xbec51d40b58b5e 0x12620a0c6f5063a 0x126637f821d8cd6) (w 0x1af2402c56d0d01 0x205c3404a3b8b82 0x19dc2f88834979f 0x4261b4810897a3)))) (q (q (q (w 0xed25e9c5b5133d 0x25cc22d4bd58846 0x12d427e497389f2 0x227a5ecc68117af) (w 0x2d125edc89b0ae6 0x17e455983330c36 0x1a4455045f99502 0x1a443cf4aa18992)) (q (w 0x1bac540479f9256 0x2f7e2be868097bb 0x2f662be840f17b1 0x2f862ee83670a7d) (w 0x1f6630a87d909fd 0x2be45f1c31d0669 0x22542b6889c97cb 0x2c465bd8b1097cf))) (q (q (w 0xd325bdc6f31355 0x1ada5f4c7090f1e 0x2fae20a893f927e 0xf842f18699133d) (w 0x253c22c86d10d9e 0x19c41594bed9276 0x2abe557892497df 0x2fc62e281a10a55)) (q (w 0x1a325f9c57d113d 0xbd42a94bf58cea 0x25ac51f42f58aa2 0x143c2954bf7924a) (w 0x1bdc2cb868c97f3 0x17e618485f897f7 0x2ff62d684010c5d 0x2ffe18284a912d1))))) (q (q (q (q (w 0x13e2600c2590c25 0x143c17a430d861a 0x1a32601c6750b0e 0x1b2a602c6750b0e) (w 0xf8c1f54c078bc2 0x24ec2f0836507c7 0x25dc29f43eb929e 0x17044ad8bfa9813)) (q (w 0x924542495b8cc6 0x28e419183350dc2 0x11361a1844c9817 0x1b7a606cb150661) (w 0x60c5834c0f8dde 0x304e1a184509823 0x3056285855f0a39 0x1a125adcb5b0d01))) (q (q (w 0xb4428149cf939e 0x2a3260bc33b066a 0x115415782b30522 0x306612a8174951b) (w 0xaba60dc17b1479 0x17c436d4c1d8336 0x19bc3e74c1f8cee 0xb3417e81268f9f)) (q (w 0x308618286c2859b 0x1b02611c28113cd 0x305c1574c25860a 0x17dc27486e0982f) (w 0x1a7c18186be984f 0xaca614c5cf0cce 0x19cc4eb4c2b8cca 0x30b602f81f293af)))) (q (q (q (w 0x13d2617c95d0661 0x199c51d4c318802 0xa4421f80c29477 0x2e4a619c0fd01b2) (w 0x8ac2ea4b938b82 0x30de287852e986b 0x2bb261cc27f0675 0x19a45ff4c3b8cce)) (q (w 0x109404080ba97ff 0x5e426184f8884b 0x30fe0728146987b 0x2fea620c9db088d) (w 0x205c3434bfb8cc6 0x3116567845c9887 0x1a32623c6fb1339 0x1634624c6610dee))) (q (q (w 0x66c06c82b49897 0x24dc6214c4d8cde 0x47c16c4c438572 0x313e1248604823f) (w 0x31460cd828f0561 0x7ca4c9c2691325 0x1a12629c1bd04da 0x1542622c42f188a)) (q (w 0x72c1c94c558cee 0x250a62bc81906d2 0xa40d349438d22 0x150c11e81b698b3) (w 0x1a444ba4c5b8a7e 0x2f862b48be092eb 0x317606580d30e2d 0x38621d80e10e31)))))) (q (q (q (q (q (w 0x244238cc2d1024d 0x81262fc56d0afa 0x1c640b74c618596 0x1a4417386b28e33) (w 0x319617286b298c7 0x319e208817b09f9 0x31a6087806f0905 0x191c32983050d7d)) (q (w 0x31b610986b698d7 0x31be12a83ff0c05 0x26e41728c6d0541 0xf641b94c6d927a) (w 0x1536217854c98e3 0xda440c897708bd 0x31ce26484f892ef 0x3ce33880f30ffd))) (q (q (w 0x1a042d78b07102d 0x1b9425b8ad28fff 0x31d63c887fc95a7 0x1afa4c0c98108b5) (w 0x25da250c4a10ba6 0x19dc54049778982 0x152c2364c778be2 0xef41c8454b8cbe)) (q (w 0x176425b86e098f3 0x31f61e5835a98f7 0x31fe372865508d9 0x1a44640c4c10d95) (w 0x29063778a409907 0xd0c2bb8ba7179d 0x19bc1778c50979f 0x321e1c384f4990b)))) (q (q (q (w 0x2be4183831d156d 0x17c0874ab797ca 0x32262ec861097cb 0x272a645c57f0d05) (w 0x8ac2e949cb85b6 0x1cc241422b87a6 0x270451f4c8d821e 0x1a3432384409383)) (q (w 0x1106376858d0be2 0x26ea647c02906b5 0x176452949bb860a 0x30d61e98c3494a7) (w 0x2d8a5cec6611739 0x1bac6144b638c1e 0x31de3748c769853 0x1102520c6731481))) (q (q (w 0x1bf44dd44418cee 0x202e2b0880a9377 0xbd2648c5610219 0x19cc60742f58cea) (w 0x2e4e3338b92981f 0x314a37bc6f712b5 0xbf461f495b8b22 0x31463378c50987f)) (q (w 0x2eca5aec56116b9 0x2dac5a34bb38d3e 0x2e4633b8b90968f 0x2c425eac41f17a9) (w 0x1bcc55b4b118c86 0xc263798308956f 0x2dda546c6711519 0x133c1f54b778412))))) (q (q (q (q (w 0x152e33d854a87d7 0x10aa2fcc6f30bf1 0x1562215c42d075e 0x3132216c5550c9e) (w 0x1b9c5d945558522 0xfae20283ea8ab3 0x241a202c66b0bf1 0x21422fcc56f0af2)) (q (w 0x147a373c84f0ac2 0x2f9a428c50b0316 0x310c4284bb395ca 0x25ec51f4be78ac2) (w 0xae434388171887 0x8ac0a54c4d8aee 0x16c42f6422b8d86 0x111a3fec7fd0eba))) (q (q (w 0x28c621783431462 0x197a624c5a11891 0x315c28f4c538a22 0x1fbc53a87ed18af) (w 0x10bc51f87b10f6e 0xf2c3614c938a16 0x323e1e48c8e992b 0x170437b85290a56)) (q (w 0x18e431f8a628def 0x103c2d7893e94c7 0x326602f800c992f 0x142c29fc3690a7d) (w 0x117401b85449937 0x1c5c3d2836b0bb6 0x18ec1f583ad0eda 0x2b7a64ec7ef1276)))) (q (q (q (w 0x15e44514adf8c76 0x1a0425a84fe993f 0x1f363e684d49943 0xda422e4ca38ece) (w 0x329e2ed8612994b 0x111a654cbe9088d 0x32ae49e897b14a2 0x1cbe384872f01a9)) (q (w 0x1a1a104c2090325 0x21f2567c92d159e 0x32b646e88df172e 0xce2657c4111941) (w 0x130447a4cb19326 0x32ce3488acd1452 0x218c433897710d9 0x32d6260879692ef))) (q (q (w 0x247c46e88f7122a 0x242c65a8906996f 0x215265ac8d511e2 0x25dc659817d159a) (w 0x9cc4668cb7196a 0x1c1c2c88623038a 0xed2139c55d035a 0x1b944bbc4e909c2)) (q (w 0xcbc0f581f504e6 0xb6c0cc80071962 0x2407a82fd05fe 0x32ce12781ea84e7) (w 0x9ca65ac3071326 0x195c328802b06ae 0x244ae828f196a 0x66415782fb01e6))))))))) (q (q (q (q (q (q (q (q (w 0xc1c126817284e7 0xf44259848d0922 0x7ac139802308aa 0x19743388cb1065e) (w 0x3cc004895d051e 0xabc17d82ff05fa 0x166c61a40f38332 0xd6453d85310056)) (q (w 0x2304079810e84e7 0x11e4237847b04e6 0x664157889705fe 0x3ce076867100ce) (w 0x1692139c4b308a9 0x156c0f581f10502 0x32d400680490096 0xad444b86510522))) (q (q (w 0x11521abc2ef0ce2 0xec4247835986ba 0xbfc3388ab70d52 0x2adc33e448f85de) (w 0x19c42c8848f0cbe 0x1aa60bc8bd88967 0x2b6448e8875111e 0x132426188f8996b)) (q (w 0x2204260888e9973 0x32d446f48819972 0x1aa446e4cb595b2 0x32d448d8873111a) (w 0xc3c354c8811192 0x246e33b87070672 0x94c2ff87070671 0x246c32f855b140a)))) (q (q (q (w 0x15740f384b30b4a 0xaac17e82ff0ce2 0x246e17789928967 0x95c187831d0d51) (w 0x1444183895b0a8e 0x246c616855d0966 0x3fc02480430096 0xbf417f82fb08de)) (q (w 0x11e423d810b06ae 0x24fa259c0ed01e6 0x258c20785af02f2 0x246448f88711216) (w 0x325c46845479116 0x2f2426188f111e6 0x1aa643d886102f2 0x209c484857711b1))) (q (q (w 0x151c46586a9104f 0x262c0de89068a8f 0x32b2354c5770ada 0x218c468cab702f2) (w 0x157441281f30d52 0xbf417782ff05b6 0x218c468887c8d53 0x234617e82ff05b6)) (q (w 0x21b2478cab71971 0x219c183879712b6 0x5e45e4486785fa 0x219e478886711e7) (w 0x219c55b8acd111d 0x19f4629486785b6 0x19f61838ab712b6 0x1aa646886a910cd))))) (q (q (q (q (w 0x2adc0bc8b971241 0x123c33e486790e2 0x12cc00680fb0a8e 0xb6c23786710886) (w 0xd5c15582fd05fe 0x3cc23c847b0216 0x219c48f42ab81da 0xbf417f82db1116)) (q (w 0x24544788796891f 0x123c354888d11ee 0x246c61688d10b22 0x3407f80490a8e) (w 0x110c1ab82ab0876 0x11bc23c80f301da 0xbf417f82db08f6 0x7aa155c10b01ea))) (q (q (w 0x66c00680491326 0x3cc08582ab0aaa 0x2f9400642ab85de 0x3cc076855506af) (w 0xa441ab448f8556 0x3cc0768671056a 0xec4248835886af 0xd6621d80e1024a)) (q (w 0x12ce15580ed021d 0x9ca1acc67106b1 0x17fc216427386ba 0x103c20888528a8f) (w 0x212233ecc5f1942 0x237446c8a4917d6 0x325c4b1467d8cfa 0x19f448c891f1216)))) (q (q (q (w 0x16bc5ad8c148cfb 0x218c437886d0aee 0x1aa617e886b16c2 0x1b9c42b87ff10a5) (w 0xbfc354817d109e 0x21c40be88548d53 0x1c1c2a3867d0d52 0x151e17e82ff05b6)) (q (w 0x1bcc31684eb1831 0xf3c1e185478a8e 0x151a33ec3af0672 0x19f422a83cb0782) (w 0xce413983af0702 0x3841ac812112ba 0x1b402f800d0876 0x264c25981e903c6))) (q (q (w 0x123c1ab8183060e 0xbfc17782fd0556 0x3b4338844305f6 0x11ec237847901e6) (w 0xa44616800c81c3 0x9a407686710566 0xa440dd800c8243 0x78e33880ed0566)) (q (w 0x2afa139c5ff0dc9 0x43c198810704a6 0x4840f485a5185e 0x11e4079826903c6) (w 0x194460e847b08de 0x19c415982910cb6 0x3b407082af032a 0x654159828f040a)))))) (q (q (q (q (q (w 0x19c407680e1055e 0xa3c4c9833a8243 0xaae24d8b9e83c7 0x1b4392862303e5) (w 0x233456c8cb686af 0x2a221acc331061e 0x21541b4841102f6 0x222c4b188f51226)) (q (w 0x43c2ae80f506b2 0x3402f8c2d12b6 0xcc427d825106ae 0xacc14884790886) (w 0xa0423d867101da 0x11bc37988810dfa 0xacc147820501e6 0x6540908281185e))) (q (q (w 0x38433880ed055e 0x23040708121132a 0x3ce5048abc81c3 0x43a090c0fb0019) (w 0x5f442d435792a6 0x5ec41f43599082 0x23621acc35902f2 0x1852247c4150822)) (q (w 0x301a259c231047a 0x24dc15245478c6e 0x18541068a108c47 0x2b24342467d8c22) (w 0x9441138c608d53 0x5c40b78145028e 0xef42d8899e82df 0x1b2a128c51f0a3a)))) (q (q (q (w 0xdca373c6970996 0x133c4cf47258f32 0x15f434447978996 0x20fe50988168fff) (w 0x231242dc48d09d9 0x158446248678cea 0x123427748d19186 0x23c6046816489df)) (q (w 0x214428e83bd0b79 0x1c9a2dec18b0a16 0x19cc46648f58e12 0x6da489c68d11ef) (w 0x18520dbc75d0e9e 0x13045924915881e 0x1136285844c923f 0x2bca49fca850675))) (q (q (w 0x17043194a05881e 0xf2464a4a09884e 0x2a264d08bdc9493 0x2afe0f9801b03d9) (w 0xcda564ca590859 0x1512592c229043e 0x1dec1b581b50bce 0x267c1d687a718ba)) (q (w 0x133c1b28458836b 0xdac62e87a28ef7 0x1c3439b4b5b86d2 0x6fc1bf85568e6f) (w 0x2f43974b618cf6 0x12fc25c87a6973f 0x301e19f89f897d7 0x205c391897b0ee5))))) (q (q (q (q (w 0x70c2ad47739042 0x2b7656e86869833 0x154a629c0410701 0x1e441b94c618b0a) (w 0x1a444a24c958f4e 0x2d62ed80b4928b 0xe4264bc2df0ebd 0x19dc36e4cad86d2)) (q (w 0x1c9638b8724996b 0x32de2958c590a51 0x2f7265cc0e3021d 0x24c4494cbb8cee) (w 0x83c10a851c997b 0x3306080810e997f 0x1e6205ac55f0169 0xd0c4284cc38e2e))) (q (q (w 0x2abe1b48aae998b 0x2aba47ac8f500b5 0x324a557c93b0fde 0x1a443584cc78ae2) (w 0x332e0c182a89993 0x3336492863b0a7d 0x320c41d89f30fe6 0x130427a4ccf8982)) (q (w 0x28fa669c40f19a3 0x33563578a439486 0x14fa4fac9f513d9 0x27d441d863b0fe6) (w 0x1fce1b485db13da 0xe0a66bc18b0541 0x940d34cd9808e 0x69e14482a0804b)))) (q (q (q (w 0x336e26285e50d95 0x147a20cc7af0831 0x202a0c6c18d0692 0x11620d9c1b306e2) (w 0x1ac22a3c3d90a8e 0x27b23d7c69505be 0x8343084cdd8d22 0xa241644cdf8c2a)) (q (w 0x33862d986ae8593 0x1502671c42f1955 0x1641ca4ce58c6a 0x33a60338cb899cf) (w 0x33ae11c823f0a81 0x25e2676c40f09e9 0x34c38749798686 0xcc01d81dc99df))) (q (q (w 0xe45cf4cf186e6 0x10bc567845919e7 0x33d634388151276 0x33de5c185b30c2d) (w 0x43440583e10bd9 0x200c5a68b5d0392 0x2ed2405cb590ff6 0x133c22c8b4d87c2)) (q (w 0x17c433b89f699f3 0x33f634986a899f7 0x233267fc347088d 0x8c40dc4d0192d2) (w 0x76a681c1db03be 0x7dc0dc4d058076 0x340c104819303ba 0x1d4e3a98d0283ef))))))) (q (q (q (q (q (q (w 0x7da683c6f51181 0x1c3438a874d0e96 0x322664486e49a13 0x342e0ed820903b9) (w 0x185c12e8b53166d 0x441c48be89a1b 0x344608c816c9a1f 0x1d6a689c9ed0e49)) (q (w 0xc045784d158e2a 0x338c1d64af1970a 0x2e1626584cf0d22 0x2c1268bc47d149d) (w 0x1e8a582c0e505fa 0x1d4e0ed853b0ea6 0x1e8e1a2836513f1 0x346617f86ff0675))) (q (q (w 0x248c44686f51355 0x6c44cf49239a32 0x268c19a4d1b86de 0x24c4604d1d8d82) (w 0x348611f875c9a3f 0x1d72691c4991181 0x3146914d2584b6 0x2ed446e4d2795d6)) (q (w 0x72468183690a7a 0x146450e86e29a53 0x34a40ed8d0b0a26 0x3d4087847d00a2) (w 0x253c49e88210eae 0xe440b897b088e 0x1a1c40a893b08b2 0x3482371cacf085e)))) (q (q (q (w 0x2ed456c8b3f16a6 0x205c49e86e31206 0x1b8e3438815129e 0xabc16d8acd1195) (w 0x43c02881df0306 0x1a1c410875701ea 0x1c343a682950dc6 0xe438787150e96)) (q (w 0x2b3c217893b08b2 0x2e7c6938687102a 0x111c22c80130072 0x205405e897b1276) (w 0x10bc3438acf102e 0x347c14a8aeb018a 0xc4634c83108dc7 0x1b3c1f086970759))) (q (q (w 0x8340ef4d218da2 0x2d6c34b880e841b 0x10bc1a1833f0f46 0x2d8c0ef4d278196) (w 0x4c1a18d0896c7 0x34a637188a49a13 0x231a56ec42f15b9 0x252a623c8c3188e)) (q (w 0x345a695c81712f6 0x10bc2238d2d8a26 0x34be343881712f6 0x311a698c47d10c5) (w 0x311e69883050946 0xee41de8725166a 0x344693834d074e 0x31743ca80cb01a6))))) (q (q (q (q (w 0x34c61828860966b 0x25ec14c8b35088d 0x34bc40e8a6d102e 0x205449d84590072) (w 0x34ce567842f0d0e 0x34d61c483691a05 0xd3462383a71a25 0x1d5c59a86391a6a)) (q (w 0x34440e8a6d1042 0x1d344a78d2f0f2a 0x317406580d30e1a 0x205449d84590072) (w 0x111c567842f0d0e 0x1a1c40b897b1a66 0x23d259acadd085e 0x2cd46944c47815e))) (q (q (w 0x1de43d34b359182 0x2ed4655815f07c2 0x1cdc465869115b2 0x2b7406980cb0e1e) (w 0x24ec22c8039102e 0x20544a78acf085e 0x2cd659a8d290d0e 0x2cd404982b91159)) (q (w 0x5e439b46e38dc6 0x2cd605e84f9019e 0x33d4689c013088d 0x1f6c40b897b166a) (w 0x24ec22c8039103e 0x2b542178681102a 0x1b3a694c6e315d6 0x3482697c6990576)))) (q (q (q (w 0x13e427a81570772 0x32c62e8737088e 0x205c4bd8add01a6 0xe44a7881f0fb6) (w 0x1a0440a893b08b2 0x1b8c6948ad5085e 0x2f4689872e9a53 0x34a415c8aeb166a)) (q (w 0x24ec3ed84590072 0x205c40a881f12f6 0x10bc371868115aa 0x17c42878c548dc7) (w 0x1db43d24d298b0a 0x2b7615c8adc8f4b 0x34ce131825d0eb9 0x21aa130c2611a49))) (q (q (w 0x218a692c8fb0946 0x23ea69bc8d30946 0x6044784d399a2e 0x345e68b88c09a77) (w 0x98411888f503b5 0x69a69ec70f0eba 0xe2468441a785be 0x348c4524d0986d2)) (q (w 0x35060628d3f9196 0x4dc17482e10eb9 0x6c40bb80af02ba 0x1c3c0ef81d711ea) (w 0x8e411d81649a87 0x8d411981649a8b 0x1cfc3ab8d4503ae 0x351c18a88f09a8f)))))) (q (q (q (q (q (w 0x6040b243158e7e 0x8d613082350466 0x2241208157015d 0x1cb43ab81dd11ea) (w 0x4544078539046a 0x1cfc34e89b30eba 0xe438787430e76 0x53c62381dc8113)) (q (w 0x203c3b1853b02ba 0x55405648f18072 0x2c404640ad8302 0x15040e580ad02ca) (w 0x1fbc4788635058e 0x1c9438787430e56 0x772046c1fb0072 0x2bc40788f50a76))) (q (q (w 0x2340ab8161058a 0xe439286170bda 0x99469d408d83f6 0x150416382c50bda) (w 0x2c60fd87ef101e 0x53e0ab814f0ec5 0x2ac0b0815d0ec5 0x14e43088267029e)) (q (w 0x7240e880b10c6a 0x22604481fb011a 0x2364d98d3d03ad 0x85c13081810629) (w 0xa2414b8115011a 0x1cec39587850eae 0x75a055c70f0e86 0x1a74105880f0a76)))) (q (q (q (w 0x2940b240b185da 0x14ec47a81d7014e 0xaec15f880f0ea6 0x2b46a240a78582) (w 0x1a6c3ae823503ba 0xa6403d880f0912 0xcfc69a87a3030a 0x10bc1c4838716b6)) (q (w 0x1d0c394873701a2 0x34c386874d0e1e 0x22203dc0bd0072 0x61414c829f0d6e) (w 0x200c396873f0eae 0x1c3c3b587430e56 0x22605e80390e4a 0x1dfc04682e50161))) (q (q (w 0xa8405380ad8e1e 0xefc39280890156 0xe9c1d483b9077a 0x1d5c223807b17d2) (w 0x208439687230e7e 0x29b440b893d12f6 0x1cdc62e82b9103a 0x116405e803901a6)) (q (w 0x10bc34088151276 0x345a03dc0d115aa 0x1ec22380898a26 0x205c4bd8aeb0dc6) (w 0x111a03dc42f0d02 0x4da053c42f1a12 0x23d40bb80af02ba 0x1a74407853b03ba))))) (q (q (q (q (w 0xee43ad86b70e4a 0x84c10883a70752 0x64c5f481f9041e 0x1c543a587170e6e) (w 0x2ae21780890072 0x199c16d89591311 0x57446581371a46 0x185c0578d4316de)) (q (w 0xee41de83bf0e4a 0x5dc5f48d39074e 0xe439b81df11ea 0x2ae0558089119a) (w 0x1c543a580890411 0x1a743a9880e8163 0x34f41308b5311ea 0x1c5438787170eb6))) (q (q (w 0x342c29e8610822b 0x1c3c3b588f504ce 0x1d4a0a7c7150e96 0xb040b2880f014a) (w 0x5dc09b82bb057a 0x7e40fd8111029e 0xef41df8725022a 0x2fa41d383a90772)) (q (w 0x111c05580b10112 0x31467a8737014e 0x1cf439f8757017a 0x24f44bd88210e5a) (w 0xe440e8a6d102e 0x1a0440a893b08b2 0x1b8c6898ad5085e 0x1a0440b897b15d6)))) (q (q (q (w 0x1ee68f807b085e 0x111c052c3bd0d6d 0x321c22340a79952 0x205c4bd881f0fb6) (w 0x1a1c40a893b08b2 0x13d2055c42f0572 0x2f40698be90772 0x207c3ed844b088e)) (q (w 0x116401c881712f6 0x10bc34388151276 0x1ec05582b9159e 0x11640098cf28157) (w 0x20544bd893b088e 0x10bc3408ad5102e 0x116401c8b348163 0x205440f893b0fb6))) (q (q (w 0x2c4217868115aa 0x1ec0558aeb0163 0x77c4058d028157 0xc742fb86dc8223) (w 0x26ec35f8643076a 0x1a7c43088c71a62 0x16b410388cd1196 0xeb45ae85bd090a)) (q (w 0x5ec27b83d918e2 0xae439b811111ea 0x1fec3cc818b0eae 0x2dbc01c870d0e9a) (w 0x207c3ed87ef0dc6 0x34c0658c5d1442 0x116456780390896 0x24dc41088151276)))))))) (q (q (q (q (q (q (q (w 0x1ec2238347147e 0xae4343881712f6 0x2d72088c0ab085e 0x105463888f516c6) (w 0x62c51f811109ea 0x32c069881f0fb6 0x112c62e87fb0f32 0x20843ab881712f6)) (q (w 0x116401c807b0156 0x10bc34388151276 0x33f2088c2b9159e 0x31c404683ad05be) (w 0x28fc27a85b907b2 0x1e640888bbf160e 0x112c0698c5d0196 0x24ec3ed84590072))) (q (q (w 0x205440f875712f6 0x1a1c5678821102e 0x1ec21782b90316 0x2c403d40ab8156) (w 0x2a2a03dc0ab15d6 0x17044ce82db1996 0xcfc1b587a28157 0x117407b8c5c8163)) (q (w 0x10bc19f80b1075a 0x134426681118196 0x22ec23e88c0822b 0x53e0198d04826f) (w 0xeb462e80f708ba 0x55621784d1099a 0x2240aec97b088d 0x33ec4624089885e)))) (q (q (q (w 0xd1c5f5870f0366 0x12dc21786e902ba 0x1a1c40b88150fde 0x205c04488c70572) (w 0x32c06982b90d0e 0xdc01781da8113 0xed20a7c14f08ba 0x28ec28386a1083e)) (q (w 0x1bec23e88d51a6e 0x5761db833f1182 0x26220b0ccff0759 0x233433385c11a62) (w 0x2dbc46580d11186 0x26720b2c94b118e 0x21b20c0c8c31a62 0x14242878c6b16ae))) (q (q (w 0x11740a781830a62 0xeb457980b118ba 0x60469286670b82 0x32c06980d1085e) (w 0x1bf4223815d067a 0x232c46380d1085e 0x130426584cf0896 0x24ec25b842f02ca)) (q (w 0x224465415d8fde 0x1d5c0ae844b119a 0x205c4bd807b102a 0x10bc15c86871042) (w 0x132c26781608113 0x53c2258c5d0112 0x1ec217815d0316 0x205c4bd88210eae))))) (q (q (q (q (w 0xae434388151276 0xeb41de86168113 0x199c360415d9632 0x24120b0c69f1186) (w 0x5820b2c6eb0dfe 0x233469888610946 0x34446581651182 0x1bac46641619296)) (q (w 0xcdc2d68c0082cb 0x1b842ec8d31168a 0x230c33386eb0632 0x288446584b7119a) (w 0x1ec21781610986 0x2074536881712f6 0x58604482b90d0e 0x6060c282e30551))) (q (q (w 0x203c12e86990f2d 0xdc0c2829903ba 0x317422e814f00aa 0x2bcc64e83ad0162) (w 0x133c265893b085e 0x4da0c9c0cb01a6 0x111c2608193067e 0x20843ab842f15ba)) (q (w 0x1a1c40a881712f6 0x2240b0807b0572 0x64e144808c82c3 0x2d74243880f0b62) (w 0xf7c39283ad0a16 0xd1c0aa873708ba 0x317406580d30686 0x53c40b897b1296)))) (q (q (q (w 0x1d5c40a893b0316 0x10bc15c86871042 0x10bc0448161088e 0x1a1c40b897b00f6) (w 0x17c465a40898572 0x1cdc69a845c82c3 0x1ad41de815517d2 0x1c343a682970c72)) (q (w 0x34c2178299029e 0x20843ab84470196 0x25ec40a893b127a 0x10bc15c8687102e) (w 0x121c40741c995ba 0x1cdc22e80b116b6 0x32c069893b022a 0x17c463041cb885e))) (q (q (w 0x1ada0e8c6770a1e 0x56405741fb853e 0x75c02d845d0476 0x23469e8d0306e6) (w 0xa8416f82e50ebe 0x1c5415c84d503f6 0x1c343a687090e4e 0xb7c056872480b7)) (q (w 0x1cdc053845d053e 0xef41df805b0986 0xd341d383a90772 0x1e643e88b850396) (w 0x1c8c3ab8c5d0f2a 0x24ec49e88210e5a 0x34c40b897b1442 0x1a1c40a81c90196)))))) (q (q (q (q (q (w 0x16e56e842f0572 0x2bcc3b381150f99 0x16ec35b408d81a6 0x1fe440786951a66) (w 0x1e3c3c9878d0a1a 0xe540ee8545069a 0xf9422e802f006e 0x1fbc04683df07b6)) (q (w 0x53c14f818501a6 0x33f4052842f1276 0x205c40f8a37127a 0x24ec0a7829f159a) (w 0x72402d88210eae 0x2b742178687102a 0x23603d82b90112 0x1543fc8a5b0b75))) (q (q (w 0xef4579876d06d6 0x23425f84b90d6e 0x16c0a78185053e 0x205c49e88210eae) (w 0x34c40f8a371276 0x205403d808915ba 0x16e21782b90d0e 0xf7c26880f908b9)) (q (w 0x317400283ad0e72 0x23606580d3085e 0x205c4bd805b088d 0x16e21782b90d0e) (w 0x2d7440785b90325 0x121c22e87250a16 0x23439b8a3f0756 0x252c06980cb02aa)))) (q (q (q (w 0x16c0c58b55029e 0x20843ab807b085e 0x205449d881712f6 0x16e04482b90d0e) (w 0x1174652838903ed 0xd343c9874a8113 0xbc01b83951a16 0x41ef83db08ba)) (q (w 0x342c01b845c811b 0x2bcc3a5836b00aa 0x6000808d0eda 0x2f43a587510111) (w 0x1cdc684845c806f 0x1db401b8013085e 0x10bc009833f0002 0x3502000c01315e6))) (q (q (w 0xcd201bcaeb00b6 0x233418c82ff0dd6 0x232c26084c3114a 0xde02d807b006e) (w 0x1c92044c5850a51 0xcd2046c0130162 0x143c04440a78282 0x2b655b88c68113)) (q (w 0xcd405686f31165 0x130426188cd0632 0x1adc0988d0d05b6 0x16c1dc83bd09fe) (w 0x1f6c40b893d00f6 0x1a0440e8a6d103e 0x3e637988c6815f 0x2bcc08ac3850905))))) (q (q (q (q (w 0x110c0098037015e 0x12fc278867f08ae 0x10bc620807b0972 0x55605e8736815f) (w 0x4be097813102c5 0x18442f7825d0c2d 0xce4124830682c7 0x347a0c9c6f5014e)) (q (w 0x64c37041c9815e 0x1bd40a0c1410327 0x229446688c10397 0x338c000844683ef) (w 0x134c26584cf0d22 0x12dc02d842f03ee 0x1d5c05780c500f6 0x24ec40b897b1042))) (q (q (w 0x1a1c40f8a37102a 0x657580370392 0x1b1a01bc6f51815 0x3dc5cf40af8cde) (w 0x97412d84168393 0xabc634884483ef 0xbc0ec80a90306 0x1cb43ab80f5006a)) (q (w 0x82615788a48153 0x117401981d90306 0x13fc0d781f70152 0xba40988133133e) (w 0x1d5c062845705b6 0x3e446640a989e2 0x90412c83190672 0xeb43c48317006a)))) (q (q (q (w 0x6bc3b688010bd2 0xc641838330806b 0xcc0ec8259114a 0x8bc0d7803508ba) (w 0x14642dc85af133e 0x2cfc3ab80a90d6e 0x12e45f5870f0366 0x208433f84c3097e)) (q (w 0x1f6c40a87ef1276 0x1a0440b893d103e 0x2c1c38f86b6806b 0x11741198cf08153) (w 0x22c0d980f7025e 0x328c4cf87910e1e 0x3454407408b8f4e 0x2eb428c8515029e))) (q (q (w 0x1ada07bc93b090e 0x53c0c385190116 0x1cfc3ab87a70e1e 0x20543f7893b1042) (w 0x1a0440b893d167e 0x1adc16d82088117 0x5540a781830a32 0x22c1ef84d108ba)) (q (w 0x110c01a8d1f01ee 0x324062807b00b6 0x2d544108757019e 0x451f88151276) (w 0x2cfc217897b088e 0xd63408817127a 0x2e1450e828d164d 0x111c59f80350d22))))))) (q (q (q (q (q (q (w 0x205c40a897b127a 0x16c03d842f0d02 0xbaa01ac0c90002 0x3e4370408b997e) (w 0x176425b8319119a 0x16e42d78d1b021a 0x203c34a808b0d6e 0x2fc22e8c950a16)) (q (w 0x1e0c06a8003017a 0x24f449d87ef0e62 0x20545f583ad126e 0xd241a18347102e) (w 0x130425c8c410d02 0x16c21784c3097e 0x32601a800100f6 0x267c68d8b5903ad))) (q (q (w 0x2e7c22e83df192a 0x1a5428c85b9029e 0x1ec67e86b30d6e 0x24f4410875700b6) (w 0x20543f7893b16aa 0x25ec2238349147e 0x42178681102e 0x22e34a808a81ef)) (q (w 0x2fc64a850b101e 0x1e0c22e80d50006 0x1e9c1d681c90e62 0x1cba001c93b1946) (w 0x14540a7880f017e 0x24ec2438bad0a32 0x1e0404586ae821b 0x53c39985170a32)))) (q (q (q (w 0x117405e815501aa 0x43400183df09a2 0x1ec02d8d1f01ee 0x20843ab80c9006a) (w 0x24ec5aa893d126e 0x111c1a48a3f102a 0x10bc340881712f6 0x2fc40740038002)) (q (w 0x287439a851501aa 0xd240018691170a 0x20544bd893d088e 0x1ec2178681102e) (w 0x2bac01a800100b6 0xbfc3758b108007 0xc644658b2d114a 0x240c69188ac806b))) (q (q (w 0x130401a88cc8117 0x31404580358986 0x1ec25b805b15d6 0xc0008513038e) (w 0x12dc01a408b8126 0x25ec22580c51a7e 0x10bc0458687102e 0x144c0e3807b00b6)) (q (w 0x642000c0010006 0x16bc59c86b7041e 0x246c19a4003927a 0x1bd437988fe806b) (w 0x1ee49e80a880b7 0x2fac3a480030159 0x1a041a48347102e 0xa5421788cb1882))))) (q (q (q (q (w 0x4449408b8002 0x2a60e588988127 0x64a056cab711fd 0x2b455b88890646) (w 0x1ec40b40c980b6 0xd203dc5af0d02 0x240c49183230dea 0x2a4064807b111a)) (q (w 0x2a60628aea806b 0x12dc000808b006a 0x344605886e806b 0xce2045c8b31112) (w 0x22e04582810632 0xa064c4b701f2 0x24f42d78b3903f6 0xd1c5f587491196))) (q (q (w 0x205c4bd84470692 0x10bc04980c90d02 0xe57580350002 0x1bd40688c0b10b9) (w 0x32643b88991122 0x2cca045c05b0115 0x16bc5d68ca307b6 0x240c23e88dc81ab)) (q (w 0x28fc223834701aa 0x20744bd893d14da 0x3240458681102e 0xd425b8001085e) (w 0xe4668aeb0006 0x1ec02d81410159 0x72c4814035818a 0xc7201ac0c5006a)))) (q (q (q (w 0x22e19c833b05f6 0x9a413a830717c5 0xd4575408b8116 0xce4577833a806b) (w 0x3264b58ca4815b 0x229406ac0d110c1 0xc8414086f5127e 0x1bd446382810672)) (q (w 0xa7c52540f79182 0x24f45838a130d6e 0x3dc2d78681102e 0x2bac460851308fa) (w 0xd404988cb0986 0x233400184c3096e 0x32845988a048007 0xd6340881f0fb6))) (q (q (w 0x2d4c11b8131166d 0x2bd467b86b70c22 0xc7207bc01315e6 0x43619a833b04ea) (w 0x2c40bf80530729 0x574579874718ba 0x32c068801319ee 0x3fc033800c80a7)) (q (w 0x130c64681eb1112 0x1b9437a805b049e 0x194432b831d0dbe 0x264c15a82fb060e) (w 0x32140cd866f183a 0x12dc22b89090aaa 0x2c608a80f680b7 0x19fc22b8443121a)))))) (q (q (q (q (w 0x111c40e8a6d127a 0x10bc340881712f6 0x195c2d68c8881ef 0xad4298832b0ca2) (w 0x66c3378c1d112e 0xd4279808b01ee 0x29b4223833d0026 0x1a0440b881d12f6)) (q (w 0x10bc27884bf0972 0x3de0628295096e 0x111c49e833d0f55 0xb6c34089db102e) (w 0x66c3378c1d112e 0x10bc07b88fb1206 0x3de25b80c50396 0x110c07b8ab700b5))) (q (q (w 0x2b4a02dc0c50cfe 0x3d407f86510a66 0x4640b8817305b2 0x9fc13a8993146a) (w 0x3de191833104d2 0x7b43f0805f0389 0x65c2e2811583ea 0x1bcc457859b063a)) (q (w 0x452097c3210502 0x21ac0cb85c50b36 0xa043798a85063a 0xce409780d10642) (w 0x231c37982810676 0x456001809300b6 0x2c622180b1116d 0xcc4439825900a5)))) (q (q (q (w 0x25ec217832301ee 0x207c51b8817127a 0x344340881d14da 0x96418c8330825f) (w 0x24f4097888d00a6 0x2074536881f146e 0x25ec2238013006a 0x4be2178681102e)) (q (w 0x267c3a3825f02fd 0x2d4c34a83bd075a 0x24f402986b30d6e 0x2074536881f146e) (w 0x25ec2238013006a 0x3442178681102e 0x2c409782db1196 0x111c009803509e6))) (q (w 0x20744bd893d14da 0x12fc25c8681102e 0x10bc22b84f10986 0x24c02d84b70cfe) (w 0x1ac1150006 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,623959865427730015098833133653),(2,220453289377796),(4,117658348609669),(11,62871669684270893469147278),(12,103366240837765),(15,8154397711225463095432),(18,810742502202318997),(26,42374253844861777413074525288957386773),(27,1148541614937071773),(34,113260906135695),(45,347129888612759056150712791292230293430293),(59,5760397469055007308873330329813009),(61,54709354136824269641678949),(68,9003096605238333579460),(69,140754602598569),(70,16949482578549265417196542980394205190),(73,756671264831758421),(80,67102983763327300746215558),(82,1711436583045472316),(83,9445881507351945978004),(84,671102871911718997),(85,51180470761048302043058988256749592596),(86,140754602557597),(87,125906229543069),(90,38388006967746293205024816),(100,12581143376865792696342),(106,85767611654165),(109,14295408774),(110,1098981675319402643),(112,123159597981865),(117,12986944728737794727953),(119,846776247090651269),(121,7708197100478707265419444872511524),(123,42373645526092741873596414889491619922),(124,17249067120),(132,314470925933311835585707646984),(134,140754602655913),(136,56826322452096741604319761990206873621),(137,8892371100950437871782),(138,42374253844861777708253955665701806101),(143,75564874335441879278280851),(144,87421308944516),(154,99135754491495030840434705),(155,786504),(167,6937316976387409642887842747416583),(170,135120634614169604),(176,9445881521099398504638),(177,61151911480016112704235382378603331625),(178,17249050750),(183,67103500272163014149587092),(192,93089354384378223936118804),(198,107598235323386772274356229),(211,11363757331797856657444),(217,108203325431501441642864647),(218,2194628656703294464478074599187154229396646857850482950165),(219,2140029502325107515398),(231,24764162152),(232,1148550411634647206),(233,1080989263015518249),(234,4464621031974131597329),(241,1153024870848028841),(254,216057927548972),(260,103365100077108),(262,732893450322704615037775151112),(270,140754468380820),(277,633901773527669423098173825172),(296,59152937982236026147248892085931458596),(313,77078245480481981489201327),(337,126033652947595385855451156),(338,7221300422609028972431230869250068),(341,139103053717710),(343,103366241058964),(347,851250156950986856),(356,126035017979635242799374362),(358,981888634763567250),(359,9261364528668149719208),(362,9076897086833086128283),(378,9187550532977523703905),(380,139100905914525),(387,12685058222),(388,1148557009375191221),(390,4686022487209387999264),(392,1720444882952609823),(395,174830805049374),(396,12818825246),(398,17114325164),(421,11953868506667541897220),(427,87421107634308),(428,711654512695975969),(443,139654687866976),(466,69823140833611887920095368),(470,224306412503116),(497,68629144009654251201440942259461283910),(500,1153054008510218409),(501,15237582624165011775561),(504,1144046262788169902),(507,1144046262788087982),(514,1148557009711145141),(524,33853465129440271045066768),(530,8892253978219175354504),(533,1080987069898621072),(534,1071984270166769830),(539,119998505593084561550655492),(544,140204444623079),(548,1544781406935744532),(550,257522661737839327822798422036),(551,77380587606836832189685934),(581,15495814512753716641818),(583,1080973868241920017),(587,9408830389920510238877),(588,139103321890964),(592,42540427933790804778689814218281549996),(597,139103053660317),(600,1135030266232471708),(601,13577312602188096593959),(602,3088737),(619,38084668604606074516504606),(623,1139531116677685405),(631,9371954918371362455710),(637,12617900199),(641,105015844151461),(642,28723585128),(656,107598382910851807147368453),(658,5192923331761572817436508843057330),(662,1062977070777794724),(671,108202919607636519910301769),(675,945889557857589533980372901967),(676,13134568226422339821604),(677,5071206587893929989214439466221718),(678,31133566489239492302766102),(679,9445818464106941358256),(682,125906229469331),(684,9408979025203169960124),(739,9445881522748665798861),(764,1035953266741813289),(785,8458527408431780868292013197697044),(800,1878068121400131634),(830,61147003104704681136616215439278194764),(852,563017031751270456),(865,1153060608667254972),(867,134152566751389),(880,1153061708313116862),(883,1720444884026613847),(891,5132066197616804108732484799856840),(900,213856219611140),(901,8191210140077953040531),(903,218254266122244),(904,1040442026653720711),(905,213858904293420),(906,222652312633348),(907,224851335888900),(908,549711270947250233615007760526),(909,15385147540416294723604),(910,1391681010038964244),(912,4685909891720541683732),(913,3547445),(919,1918587496001439842308),(923,135120634412843012),(926,3547421),(930,3318049),(931,3350817),(935,3252519),(938,113945095673674101466365960),(939,3547433),(940,126941269622481847775969294),(942,217707194990636),(943,222105241501740),(944,224854020571180),(946,213861052039244),(947,216060075294796),(948,4132331908230449299472),(950,222657145061452),(951,15237560095721782919194),(952,9371846778646742966353),(953,13909227868335211053076),(954,8191210155471250104470),(955,1026930671908069381),(956,15385134048311459332122),(957,12618144951404268740681),(958,2250764014361342476316),(965,1153060604975915181),(966,3252549),(971,38386900045993434027507756),(974,140749636362385),(975,572025878461530172),(976,41211057936378048911392574108870181030),(978,3763586205431351590988),(979,217709342736460),(980,140204712960181),(981,940908182781512208340898259004),(982,107598382910851808959569961),(983,1711436585125765173),(985,9408965512753543889007),(986,3449173),(988,208924055150717),(990,108202919607636519171989542),(992,314474552673922235021151223861),(994,3514711),(995,1032473428561865710277509947433),(996,1026930674324283433),(997,633901773896676373164203933900),(999,1031423831812767891),(1004,34156213156237183216386080),(1005,3514721),(1006,17248821368),(1007,8486403092793753395252),(1009,8855473082259450224692),(1010,9371972920119111884869),(1011,1026918033095172228),(1012,124807187701924),(1013,3121509),(1014,3481957),(1015,3383655),(1017,314473646385417427664969064521),(1018,3481959),(1022,980486596373007170792585642030),(1023,1693419987928686648),(1026,206716307038281),(1028,140750106124433),(1030,103366241058973),(1031,1860053722890649650),(1032,9372026978707803414633),(1033,131956697145449),(1036,13208332683068834390054),(1037,1148555909729329329),(1041,9371972920119112179817),(1042,8412616104406569263134),(1043,1080989268317249641),(1045,99136086640974748669059080),(1046,125357748330601),(1050,1148553161084879025),(1051,8412670170691841892436),(1055,13909331477518141268036),(1064,107598235332395619655786537),(1069,8265145769249180598430),(1075,16712130662),(1088,1144031963700273247),(1099,124806717800596),(1108,13208364209916567248966),(1109,140750240522385),(1114,140753528930479),(1128,126459139006569),(1136,9445881522748397494460),(1145,4464580493531580456989),(1147,16712130686),(1161,1153058410180968574),(1162,111225344864159682557190192),(1167,38386973832974676936359956),(1170,12618036868861838114889),(1171,12618036870511105556559),(1172,131956831363177),(1173,1720444885033271358),(1174,1540282755446382614),(1175,779213455781740692),(1176,14021056788619290386500),(1177,4612194980716322824228),(1178,1720444882952806462),(1179,3416421),(1180,108313439240333),(1181,3383639),(1182,3416445),(1183,140749300940957),(1184,1080990362527146085),(1185,4686036004055785652256),(1186,14093884498193834369086),(1187,1540282755446104086),(1188,9445881522748330311893),(1189,186922815889428),(1190,12147925126),(1191,3383679),(1192,3137917),(1193,10671546500),(1194,3121521),(1195,37783433377478385121165392),(1196,8744567407048492089396),(1197,1085494515534733448),(1198,12819202207),(1199,13208364209916567396422),(1200,16710795336),(1201,8053751880),(1202,8053850184),(1203,25703686248),(1204,1148557009576755388),(1206,9003002017000365129797),(1207,1148505326489878670),(1208,140204712886453),(1209,3579091736498884837398),(1210,4686036005155297280032),(1211,140202699489439),(1212,107598235323379625314820132),(1213,3416405),(1214,2892117),(1215,3579091736498885148704),(1216,115465033918161135642271766),(1217,846776247359185044),(1218,139646433230920),(1219,86867861635102),(1220,9445881522748867313852),(1221,837769048171552933),(1222,1646676),(1223,688200),(1224,1112523260997050516),(1225,12483698857),(1226,140753663131817),(1227,85768350007324),(1228,900801844728102964),(1229,9999908916),(1230,9445872508951536042172),(1231,3320765255823988736044),(1232,1148557009375584445),(1233,1720513059183648862),(1234,1098995419684708499),(1235,77380661380311127191584943),(1236,633902378470253129724186722479),(1237,140754602557599),(1238,1153061704957296812),(1239,860283745827127432),(1240,1135037413527888044),(1241,31131979875570177766735876),(1242,121510330744989),(1243,17181409343),(1244,3416373),(1245,139104395829405),(1246,99136086640974748803473425),(1247,17180385341),(1248,1607840598013395017),(1249,3579051200253008281620),(1250,3514709),(1251,1148557009912496360),(1252,1085495064887853192),(1253,1153060607592603709),(1254,3449209),(1255,22885113912),(1256,1720444883154198590),(1257,77380587593335931865440432),(1258,9335097462319832473764),(1259,633902378359608698477062373582),(1260,633902378211994207992644591822),(1261,22885113960),(1262,1044934630963486856),(1263,38386973832971928157290518),(1264,14429642884),(1265,954846142989500446),(1266,1085478022457639048),(1267,140754468339869),(1268,3121529),(1269,10537312390),(1270,14093884496544566927454),(1271,1157562007659987028),(1272,11363568181163262910484),(1273,3449175),(1274,314473646385412919117069566022),(1275,9445881522749001547998),(1276,3320765255821304053764),(1277,9445881522749001416894),(1278,623995533130310267332200071364),(1279,139100905971886),(1280,194072191909948),(1281,4612235510913610252320),(1283,178676679950412),(1284,633901773564580930594388123824),(1285,12618144956902162448454),(1286,2793801),(1287,16712114228),(1288,37480722248671019093557292),(1290,235851754487888),(1291,210562987049040),(1292,841872979896963243124768546898),(1293,732891939054749636707565772838),(1294,208915733127276),(1295,76473634987712128990462130),(1296,1531270608053510173),(1297,140750240481341),(1298,131956697178221),(1299,633898146676441616215547707565),(1300,4612235510914549776416),(1301,9445818464106941382829),(1302,4685909891720340357152),(1303,9445813961054250926224),(1304,31435797944143150066507784),(1305,1607853794636169276),(1306,140204578291884),(1307,3514697),(1308,140749300818077),(1309,9445872513900143747292),(1310,12987016787982039646225),(1311,1531279404348096585),(1312,140204444549301),(1313,1715926989070286921),(1314,4949482416688577839808586030161940),(1315,14021056788617746677780),(1316,1153060606586691772),(1317,8412616116498780954676),(1318,33854018585804027250196524),(1319,125357748035653),(1320,1711436586065436741),(1321,8892393620595224207441),(1322,99517815898244),(1323,1878069769795043388),(1324,1040433780048076967),(1325,99136086609449551411879944),(1326,8117414171977157157004),(1327,4612068855185597153309),(1328,99136086640987943144570948),(1329,562996686692442132),(1330,4612235516961259929620),(1331,14021056788619290386452),(1332,13134635782615975370820),(1333,423386199433068564),(1334,3481969),(1335,99136086627470547662479430),(1336,2924873),(1337,126033652947593186630729748),(1338,3481929),(1339,900799097895395409),(1340,8117414155483744444549),(1341,8560320698775009263749),(1342,1720444882952634419),(1343,77078245480485829578571935),(1344,9445881522749001547966),(1345,12618144956902162473030),(1346,12685000861),(1347,7822131125819473125460),(1348,9408979023553701068989),(1350,66498779337639292866560134),(1351,8117414156583860076691),(1352,208915598377011),(1353,9371909852130196578344),(1354,1139547611433173224),(1355,38386973832974677473402909),(1356,9933226007),(1357,4686035991410395021332),(1358,9003038032051945513128),(1359,140749300924575),(1360,4686035998005518393373),(1361,1711436586065731685),(1362,2039894),(1363,67103426624814251014062222),(1364,38387490413869084560539692),(1365,2039892),(1366,188572754493520),(1367,124825428261900238379884582),(1368,1927609368179515493),(1369,16980091054),(1370,3800421139085892173844),(1371,17114734773),(1372,12581165904211053658180),(1373,140753663131807),(1374,14020088513050473963580),(1375,1044931881915957381),(1376,9076870068535266418886),(1377,140754602598545),(1378,140753394696365),(1379,9445813959957289730236),(1380,71939646596761015184359593),(1381,563016480854794300),(1382,572025880273813564),(1384,1098981675319574661),(1385,42374213577183543791396743290506854422),(1386,4464580491881843695638),(1387,75564874335441879278280861),(1388,4686036011203080994878),(1389,8117414171977157157012),(1391,544992736160948244),(1392,140753663148213),(1393,136351521906729),(1394,1035937873579024425),(1395,139101040255119),(1396,8855473099851636269140),(1397,544992735355641876),(1398,77380587633871627650638012),(1400,633902378211998707192077475997),(1402,309519165997544756919897989124),(1403,1080973869852729385),(1404,140753663074477),(1405,9261364533069014925476),(1406,1153060608130064552),(1407,7896021713497137275014),(1408,14093884498192089202719),(1409,125355601207437),(1410,1026941673467609245),(1411,15385147566807795408932),(1412,3136320334185749331972),(1413,99136086640987943144554504),(1414,126037453485805520191922244),(1415,1080994217999442085),(1416,77380587620352029118341288),(1417,9076766473646993752159),(1418,12483698833),(1419,12617908287),(1421,1585320401255530527),(1422,572010485097414688),(1423,1585336894333083680),(1424,9408979020803647135934),(1425,5192923331761572848961158693486764),(1426,140753394712749),(1428,140204712845471),(1429,77380587633871627382005948),(1430,1148557009710989502),(1431,1153061704957296799),(1436,15385147569556574478372),(1437,140750106263615),(1438,208915598377019),(1439,208915598368797),(1440,9408965508355497582782),(1441,1720444884831576111),(1442,1148557009576886460),(1443,968373434143703152),(1444,37480832969667857997201452),(1445,1148550408748531871),(1446,14093884498192559104071),(1447,25390246441303524251942918),(1448,9408979023553701462238),(1449,208915598286893),(1450,15385147564608570695757),(1451,13208337187768711176199),(1452,13208337187768912715823),(1454,4464598511229094789156),(1455,108202698242201286787850313),(1456,8560329705974398263431),(1458,77380661380308928101482672),(1459,13134568226422474448964),(1460,17249050736),(1461,17247993968),(1462,200664764760108),(1463,141295700902000),(1464,9445881516150925017278),(1465,122609975935006),(1466,115465402853049207104331808),(1467,114861087508177387602190381),(1468,99135754568059523376398344),(1469,140203907219615),(1470,11879186448),(1471,14610325770565971460142),(1472,1720444884026376251),(1473,14021056788617746849869),(1475,33853944789827131569438764),(1476,33853944789827131569438781),(1477,208915598630972),(1478,1148553161084747948),(1479,14056905430107817787460),(1480,1148550411634450633),(1481,9445872508951535780027),(1482,4686035998008270094368),(1483,4686035998005988163615),(1484,1824027674583752780),(1485,1783495277937418316),(1486,1148557009912430780),(1488,16174760113),(1489,1130537659036631188),(1490,9076798001593969721415),(1491,126037194979186909125451844),(1492,126035128889807458127224900),(1493,15385071003414905503812),(1494,208915598770267),(1495,74357498236005667501834374),(1496,3579091735399373209620),(1497,1035937876733272169),(1498,1720444885033402462),(1499,8117490733720443977873),(1500,7674638264415529607308),(1501,107599010100150317097787465),(1502,277331515718200808123054522372),(1504,13208337187768711651407),(1505,12986944721041146249247),(1506,42374132388109497791104689175079125030),(1507,23690420328),(1508,544992736026804256),(1509,981886983952621719),(1510,207264452165664),(1511,6678284371163511169097),(1512,140203907670193),(1513,309519165997544756920166334510),(1514,132506252427473),(1515,1697910392141512736),(1516,4464621025928227135520),(1517,8855464068462723014696),(1518,1148557009711120574),(1519,206716307120201),(1520,13208377720165357969481),(1521,140754602655916),(1522,92918800089223),(1523,4464575992129231691817),(1525,1783478785128718412),(1526,68623971428218807656865558221071826988),(1527,959370086871089300),(1528,73753367372096930460377261),(1529,8855193826645483528232),(1530,1153058410180968679),(1531,31133566520765790011670601),(1532,9003074085041173471396),(1533,1139547611433148645),(1534,9445818464103182475345),(1535,140204712829085),(1537,1121527164602982497),(1538,1153058410180960485),(1539,222854899623056136557652131844),(1540,12654961887705280823366),(1542,104466222629009),(1543,1148555360644874430),(1544,15385327720139007524965),(1545,1531279404348022804),(1546,13134590746619634556964),(1547,1153024870847832212),(1548,609138438938087850119192182918),(1549,12987016787982039638033),(1550,1031427680908943508),(1551,9445881521099398504670),(1552,1153060608667254941),(1553,1153060609002381469),(1554,9445872513900345000093),(1555,9445881516149314142367),(1556,140204712960173),(1557,1121499673456427156),(1558,1044931881915957383),(1559,103365905580191),(1560,193528073035870),(1561,118209647952019),(1562,138554573168781),(1563,9003056070092773687460),(1564,140750106206353),(1565,9445872513900143747260),(1566,1585320400987086877),(1567,120958427046042),(1568,544992735221399620),(1569,1878056575655624777),(1570,4464503925739234983958),(1572,1139547611433148585),(1573,1139547611433148647),(1574,36573732668496475066900521),(1575,1144046262788145329),(1576,1031427681311695017),(1577,963883583378350217),(1578,9408911461862038323398),(1579,487343506729484181095382454188539709521961),(1580,887308094182588581),(1581,886453928013460644046087454726),(1582,1842018980395655174),(1583,1080990362527146057),(1585,1711437685778194461),(1586,1711436586065240109),(1587,12986944728737324982289),(1590,15385147538217070116909),(1591,131957436235919),(1592,12027736547755672788998),(1593,1585336894332600351),(1594,3006791),(1595,1148557009375518910),(1596,99135939067026007887781958),(1597,1153061705090981983),(1598,1067469673342738564),(1599,631423777755100336306609701014),(1600,14093884496544365551703),(1601,14093884498193632993367),(1602,125906632220841),(1605,1693419987928547369),(1606,74961665921338910543364244),(1607,995412079304810661),(1608,13208413752811003355174),(1609,257522661737848336671320866857),(1610,30830929165428868883472390),(1611,14905532195049400811564),(1612,92918531563652),(1613,108202919607636520111628361),(1615,9371702663459204046949),(1616,544992736026689568),(1617,38084705520614419095715870),(1619,111225861386506744800010288),(1621,15385147574503101579341),(1622,99135754595085519656919108),(1623,4464580493530171179025),(1624,140750240563369),(1625,8818336396986193051784),(1627,604186074354943536044875022504),(1628,86321730224261),(1629,1148557009174192318),(1630,15100870713),(1631,13134550210374361653293),(1632,118208171507848),(1633,179771359150084),(1634,881444743842984925567394422825),(1635,31133566489239492303028265),(1636,1711437685778645052),(1638,886468435344661454830715985993),(1639,314474552969101674194794111049),(1640,1585336894333050960),(1641,12987079847173117632585),(1642,37783433354955437638303817),(1643,93091014622876103306788905),(1644,1035941177416278159),(1645,14093884496543895789647),(1646,14093884498193834369118),(1647,13577312605488242360365),(1648,1711436586065731661),(1649,15385147574503235821645),(1650,13208422760010325221414),(1651,99135754491495030974652433),(1652,92919269867653),(1653,13208337187768711503919),(1654,1585329197751713865),(1655,14647097629632178044934),(1660,115465033918169381509677135),(1664,1139544860908814462),(1667,17249067104),(1671,30225949715258441121996806),(1672,7010605008561659625614),(1676,139103321890992),(1678,945863570601637366855120183390),(1680,123324527485173324740878398),(1683,562167573412603534570866997347470645829638),(1684,1148550411634647238),(1685,207263781003284),(1686,123701836816453),(1687,1720444882952626235),(1688,16980090908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570541,get4 s2570541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd444180f710d1 0xdc4cb4053821a 0x1cc1ca8483130e 0x117407a810f00a2) (w 0xef465183df07b6 0x111c35986b7090e 0x25ec49e893b146e 0x1a0440b8815103e)) (q (w 0xb6c33f84570886 0x14e21784b700a6 0x240c446803710e5 0x43201bc4b700a6) (w 0x2bd435b82db1a0e 0x24f449d84470222 0x1a0440b881512f6 0x133426880d3085e))) (q (q (w 0x229406880371196 0xc02d8115006a 0x14b2001c093018a 0xd62cd81970b8a) (w 0x1eaa001c0031199 0x19bc60e889705b6 0xc57540378336 0xd6c03381f48007)) (q (w 0x25744c9833080a7 0x2c618483e880b7 0xbcc07bc31d1961 0x446375810d0606) (w 0x2c617f86eb0161 0x45637582ff0219 0xe00181110125 0x4be617819703e9)))) (q (q (q (w 0x113c64286a30941 0x2654134878b1326 0x4ce33582ff1a32 0x5d2001c0031199) (w 0x27607f809d0e32 0x316a0a0c6431321 0x1f4015415d96ae 0x232c01b88c28323)) (q (w 0x64e31c82a0806f 0x224c4608d2d006d 0x24f457580c50002 0x205c4bd8447067a) (w 0x30da01bc42f0d02 0x64c35941af8b16 0x19dc19382728327 0x18442ec86e08393))) (q (q (w 0x19bc0cd81ae8397 0x7de37a808a83b3 0x434178830101ed 0x2ca086c6f501ef) (w 0x9e410241fb812a 0x434430420b84da 0x552086c0011126 0x192c56b420f81a6)) (q (w 0x85e0628c8c8423 0x19fc22b844315d6 0xfec276423389e2 0x24a11ac9fb1502) (w 0x8ee56a80f50466 0x8ce56a80f50465 0x211a001c0030475 0x7dc452423b882a))))) (q (q (q (q (w 0x5ba0fbc0931182 0xc0fb416f822e 0x906349877883ef 0x19c42785550019) (w 0x18c212dc05f00da 0x230212fc4270b46 0x34408640038006 0x2334575800303ee)) (q (w 0x4362ef86148007 0x10e0b9804302e1 0x10a02dc11900b5 0x51a021c05b12ba) (w 0x9fc04241f780b6 0x7dc0a1833107a2 0x4ca0fbc05b12ba 0x98646581338dfe))) (q (q (w 0xc26086ab006d 0x98613088c0806f 0x32142cf899303e9 0xdc13042678336) (w 0xde00184c10126 0x9ce02f80ff021d 0x22920b7c0fb02dd 0x9d44ae4037806e)) (q (w 0x2a7a146c3350676 0xa3418182f31326 0xcc215ec6ff0533 0x43c15b82af03ca) (w 0x2b6456a830f01ea 0x98404980370006 0xde04980370466 0x7aa049c2331181)))) (q (q (q (w 0xda119c1bb00be 0x301a01bc8a50152 0x178c36640a9868a 0x1174017839284c3) (w 0x28dc40a893b06d6 0x162c0f8402f903e 0xaf446542b7837e 0xafe2178c40857b)) (q (w 0x6d2109c2130541 0xb7c40781370a2a 0x2bac50e8c65052e 0x24f467187ef159a) (w 0x1a443408817102a 0x133c2658037085e 0xaf400184c1057e 0x134c260887b1182))) (q (q (w 0x6d600088930006 0x236443186fd1845 0x1d3c3d342bd91ba 0x2dac61188c6857f) (w 0x57c3b742c19196 0x349c0548d210c72 0x32c223833f0ef6 0x116401c8c5d129e)) (q (w 0x57e217844b1276 0x24a10bc0f5042d 0x83c0af88bb08fa 0x25ec49d84590072) (w 0x2b545758817102a 0xdc0da80030d02 0x60008893085e 0x154a001cba1066d)))))) (q (q (q (q (q (w 0x30d4015403787ee 0x24e0bc8b968057 0x8fc0afc2150ef9 0xb1625b87b2836b) (w 0x150c31a85091489 0xbae2c98bf4858f 0x2af2176c19713a9 0x260c0fb42f192aa)) (q (w 0x154a077c2fd01de 0x6ec0f941f78bea 0x17ec31741bb84da 0x10bc0648a3e8613) (w 0xc56185880c8193 0x23221a3c9d50409 0x1fa41a343498002 0x7d412189ff18a2))) (q (q (w 0x1cc2cf834783e2 0x9cc09043738336 0xe1e52186b28243 0xcc21c4c47f0691) (w 0x231c16d830f0502 0x130466983871256 0x244a1c3c42f0d22 0x2a8a1c9c5a10dda)) (q (w 0x144c4638a2514d2 0xe1c1c988cc874f 0x20e43f68833074e 0x2e9c3db89c50faa) (w 0x22ec52788c1147e 0xd24332842f1196 0x32621c3c3890a26 0x1c042ea438980ce)))) (q (q (q (w 0x194411483cb0d1a 0x225c15a852f0a56 0x66c2ce8665183a 0x6b41b482c68727) (w 0x1fbc15b81f1118a 0x112c00687b100be 0x15541c980c501d2 0x22ec461859d0336)) (q (w 0x14aa15bc665085e 0xadc1a442c798fa 0xd2424088cb070e 0x1be40f182b0856f) (w 0x29ba0f1c66505fe 0x142c1b4851f14e2 0x23142c98a94870f 0x2304463840f070e))) (q (q (w 0x11fc33288bb149e 0x174c5ce43879892 0x25f451f43938ab2 0x28fc4be8cd2874f) (w 0x78c0c183868753 0x5021d5c349056e 0xeae15b83ab05fe 0x19d4217844d1189)) (q (w 0xeac06283871176 0xd2415b81e30306 0x66c1a341e39186 0x78c2ce85550712) (w 0xd2424082b70692 0x23142ed8cce83c7 0x232c45d88c1118e 0x14ac0138c7c856f))))) (q (q (q (q (w 0xd841d240278a5e 0x92462783f1075e 0x6fc3888379085a 0xa3c4c5406380c6) (w 0x245a1a3c2b3055e 0x16cc5e943618dde 0xe9655c8446870f 0xe944e286351561)) (q (w 0x303a1d5c5af088e 0x19844e343bf8646 0x78e0f188a487e3 0x23021fbc35b13f9) (w 0x1234257441788fe 0x30743f48026884f 0x113623f88fe804f 0x7da1d2c3430749))) (q (q (w 0x1b92243c20514b2 0x14b2244c17518de 0xac2cf819d06a6 0xa8a015c19d06a6) (w 0x120445d42a3802a 0x128e2178bf68943 0x10bc1a184491249 0x9d419780428893)) (q (w 0xd2438188c08087 0xcbc02d8148899b 0xb6c58b44d184ea 0xeae1a183aa89ab) (w 0x2492283cb6d0b75 0x2992286c40f155a 0x10bc3488c830c12 0x253c2ec8c828a2b)))) (q (q (q (w 0xadc46187d31806 0x10bc1c283ab19a6 0x145427a451789e2 0x1ec44bd894f0faa) (w 0x128228ac42f0896 0x1bbc46685178a2e 0x231c26683490e02 0x133646583490e02)) (q (w 0xda449286351811 0x176c26085198fe6 0x145626085148a3f 0x1dd2299c6ef1199) (w 0x25f427a4325864a 0x17645fe45398896 0x130464186af09ea 0x2eec15f453b8d22))) (q (q (w 0xafe25f84b902ba 0xd2229ec6630d19 0x11044664593882e 0xa0429d859f918a) (w 0x25ec3ea89c51066 0x10bc51f87b1129e 0xeac1a484cd118e 0x2faa1d5c42f0b26)) (q (w 0xafc25145b18e9e 0x71c28583690192 0x1edc3f687b10fde 0x164c1d5842f147e) (w 0x14ea15fc3490942 0x1f1449e87d3107a 0x23121d5c7bf1276 0x1284260842f124a))))))) (q (q (q (q (q (q (w 0x230c33182eb0756 0x198c48943ab8502 0x168415f88c30a77 0x105c1d584cd0692) (w 0xeae15f8349099a 0x23ea2c9c59d1185 0x11fc15b45a188fe 0x168433182eb070a)) (q (w 0x13341a482bf0756 0x1a343398376856f 0xadc2c985a10cc6 0xd24266800112ca) (w 0x145c46342b7857e 0xade15b83ab0692 0x14ea15fc2bf1185 0xd2426682bf0b3a))) (q (q (w 0x134215bc8cb056e 0x13ac1d8849f010a 0x10c02d816d07fa 0x4bc13a827f065a) (w 0xe42021cce9060a 0xe042ad405b8802 0xadc37c8348825f 0xafe2ed8518856f)) (q (w 0xb021bbc1830a5d 0xda454b88610a3e 0xbac46286ab085e 0x102c2d842c18cc2) (w 0x1fc41c8892502ba 0xd0c621879b0f7e 0x71c217850b0192 0x167446288c306d2)))) (q (q (q (w 0x198417582c11226 0x12840f182b7082e 0xb064ae83348193 0xce431882531565) (w 0xbae27a84010676 0xcec19a8245089d 0x21b4602886a8757 0x13365fa88c4893f)) (q (w 0x103c1d3c3a709e9 0x1334462858d118e 0x10bc25084c10cc2 0x23142c388c289a3) (w 0x230433084cd09a2 0x165c48344cd88fe 0x2fdc25044d18b1a 0x2bb44634517885e))) (q (q (w 0x19843268d311186 0x230c2cb88c68a33 0x147c28cc5190d1a 0x10bc26085170942) (w 0x105c06884cd0cc2 0x112454b85188a2f 0x130425083690a3e 0x145c2668661085e)) (q (w 0x30a418e4449882e 0x1eb228bc6df099b 0xd0c4c485ad1382 0xc742ff86dc8a33) (w 0xc0c182886d1566 0x87c1c9453b8d3e 0x2174220859393ce 0x16763308989113a))))) (q (q (q (q (w 0x14642688593093d 0x238433089890b3a 0x1984346853b1312 0x21ac30f89e6893f) (w 0x30a45f144d18b4e 0x1a344c484d10a77 0x16452d44d18cc2 0xc7445a86dc8b27)) (q (w 0x1686181859d9566 0x123436d861913ad 0x15644b484af0766 0x156634f86611312) (w 0x224c21785191185 0x198422185590b0e 0xc0c34f859c8a33 0x127c09585190b3b))) (q (q (w 0x11fc330868d085e 0x187c28985a6893f 0x156409589e709a2 0x11fc330868d1312) (w 0xe1429a859d09a3 0x1284466849f0886 0x112622488f70192 0x1a7c36e83fb13f5)) (q (w 0x127e17f88a487f7 0x315a1d4c42f0751 0x1f0c49b8a750fea 0x292c505850b0f7e) (w 0x10bc44888ad115e 0x22ca28cc369070a 0x156645888ad0a3e 0xea4458858d1165)))) (q (q (q (w 0xea645688af0a32 0x161c459851f1161 0x22e445683a917f6 0x504452451985fe) (w 0x2bf41d488b88b3b 0x1a8c14785248753 0x22e2292c78b040a 0x2fec2c385250ab2)) (q (w 0xcd419d82450752 0x1464330868d085e 0x1984217868d08fe 0x224464988b08753) (w 0xe1458888af1496 0x231c28f88c08a33 0x30ec23f88cd118a 0x19d4326842f0a32))) (q (q (w 0x324250849f0752 0x2b141c943a98892 0x262426885870882 0xfc433984810cc2) (w 0x1a7c33985a10886 0x32637c80c90752 0x9ec3518b23089d 0xe4e19b8b1504de)) (q (w 0xa921d4c48d0769 0xc72152c2a91396 0x279c4c48335043e 0x172418e43f1860a) (w 0x15743308a948883 0x158c25044498192 0x113e22480c910ce 0x231a268c6610ded)))))) (q (q (q (q (q (w 0x230c26884a10ad2 0x157422188670902 0x113c224864f0192 0x31dc22089888193) (w 0x113e2f986308893 0x31641ad83031491 0x1614294852b0052 0x134628786670b82)) (q (w 0x87228cc0c90691 0x324464451f81ca 0x1a60348cb88a4b 0x254c030c061021d) (w 0x1b9c64a4559801a 0x13d420685470c16 0xe449d894f0faa 0x2a5c53587b112f6))) (q (q (w 0x130421780d11442 0x31dc220862a8a8f 0x155a2d0cbd10be2 0x18c00640498092) (w 0x29241ad406381b2 0x106c31945a7834a 0x1a845d08351076a 0x13443e445b18a52)) (q (w 0x17d44e945bd912a 0x21742bc8ab310d6 0x28822eac3050aba 0x17d455945e9939e) (w 0x17be15c88928bdb 0x17ee46185791125 0x149419d8ba11726 0x17a42ea46198a32)))) (q (q (q (w 0x10bc30c82f31742 0x175629285ef0a32 0x22522f4c1d317b5 0x15fc449461995ee) (w 0x14942ea861f918e 0x17040d545d58a32 0x17d40f68abf0c56 0xc0c1798ab314b2)) (q (w 0x18e614a8281132a 0x5ec4ef8217123d 0xc3c13f8847082a 0xcd419d88c710f6) (w 0xa6427884570886 0x193e03988ba842f 0x18e40648217026d 0x4de28c855d0baa))) (q (q (w 0x193c10bc99303e5 0x4dc18182f314b2 0x4de28c855d0baa 0x30ec5c986530b61) (w 0x23122d8c5c10cce 0x327c4874137826e 0x15742de85b10b42 0x228c2bf891c8b7b)) (q (w 0x27ec1fd83a88bab 0x25a44c483cf099a 0x17a433385d50cee 0x170448743a98b7a) (w 0x228c2fa85790c56 0x15745d085a11566 0x17fc65d45bd85e6 0x17542668ab30c73))))) (q (q (q (q (w 0xea61d485bd0bd2 0x20422dec5a11199 0x123411a464f8222 0x19dc266896913f6) (w 0x115c27888cd0cce 0x4444c2448d8532 0x15742de864f091a 0x193e2ff8552891b)) (q (w 0x1cc28788df0cee 0x2afc0f681f30356 0xbcc559899314b2 0x110c1d4848d0606) (w 0x269a246c2950aba 0x30ec1798ab31742 0x17e42bf89110b82 0x2312330c69f0aba))) (q (q (w 0x149428c8137091a 0x22bc2bc8890826f 0x111c1f0808c891b 0x25ec4a786d1163a) (w 0x1f543e98039017a 0x25cc27c8a2d1762 0x1232046c42f0982 0x169c453466595fa)) (q (w 0x17042d8852b0a52 0x110c33286670a1e 0x4dc29285190aba 0x22cc2bf88908ccb) (w 0x1464332861e8d1b 0x17d4315461f8a4a 0x1a3455985c11742 0x187c17982ff091a)))) (q (q (q (w 0x4dc29285190aba 0x7b230fc995091b 0x66c176899314b2 0x204c176c50f190a) (w 0x149430f855d114a 0x187e28c848d026e 0x29644538073042d 0x187c18182f305fe)) (q (w 0x4dc28c855d091a 0x15fc2d88910891b 0x23230fc55d0bf2 0x204c0bc82811676) (w 0xa641b988fd110e 0x21b430f889d0266 0x235c458851f05fe 0x4dc2928519091a))) (q (q (w 0x16c42bc890e811b 0x15742d088df1146 0x17a43d485d48267 0x2272099c3a90266) (w 0x4ca246c9170cc2 0x4ce24683a905fe 0x20421d4c1111171 0x16f41d482ed022a)) (q (w 0x250448341158aba 0x235c45883730162 0x2340998115122e 0x149428c8443026e) (w 0x14a417f85a6811b 0x143c2e084d10a56 0x2ecc44f889b0cce 0x265446341158aba)))))))) (q (q (q (q (q (q (q (w 0x15f42bb81150267 0x4de22183850b06 0x2b241f68c2d0701 0xa0455985f50c62) (w 0xdce179830314b2 0x4dc4628457118e 0x160c2be8577022a 0x1574221808d070a)) (q (w 0x2da2046c5250a32 0x149428c88930afe 0x6740d74115811a 0x3fc021413786a6) (w 0x5ec07a89728087 0x18141ff8847009e 0x10b413f826910f6 0xde40df87110086))) (q (q (w 0x1bac37f86fd08ae 0x25ec50c404380e6 0x24b40a387bf0d76 0x35c64680f50182) (w 0x199c21784570886 0x4dc021800c828f 0x10bc26081470cce 0x151c430850f0dfe)) (q (w 0x22ec2ae86ff1182 0x324355881316d6 0x1bac46688a50dfa 0x2b4403182b28087) (w 0x85a031c8270aba 0x18c14780c994b2 0xbb4413807313ba 0x149422180430cd6)))) (q (q (q (w 0x45404686eb0dfa 0x218a021c5190aba 0x234c46f88a70a8e 0x29640f9807311b2) (w 0xcbc179830505fe 0x45446280430606 0x1bfc37e85190aba 0x13d2021c08d0dd6)) (q (w 0x15f45b440638faa 0x1464292808d0086 0x23603980c88087 0x225444f85b11135) (w 0x2dac000855d0266 0x42b785670ac2 0x32602186ab0a4a 0x45610b824f0c55))) (q (q (w 0x264c0398ab30b82 0x217443782bd10d6 0x4ce18282f30d56 0x1304510897d05d5) (w 0x4de000855d085e 0x225444d8a091131 0x18ac2e088fa828f 0x1cc10b824f04be)) (q (w 0x4dc0a388bb035f 0x24a4000855d1742 0x4cc00082f31566 0x15bc2ae80c90a6a) (w 0x149400085610ace 0x26a445141378086 0x170446141479136 0x85e10b824f0c56))))) (q (q (q (q (w 0x21f409c807900ed 0x1b403983591092 0x1cf449d8927042e 0x10bc51087bb0f62) (w 0x34400085610aba 0x44446f4077845e 0x51c14c8077035e 0x15842b7855d1742)) (q (w 0xb6c55988c70002 0x42b3830505e6 0x157406481370266 0x42b085670ade) (w 0x45203bc0430a4a 0x25640398ab31326 0x1dc45388911166 0x32417f82f30d56))) (q (q (w 0x15842b3856f0aba 0x2dac02185250002 0x1aac29280010ace 0x15b400040778086) (w 0x10c03b852500f3 0xde01b85568087 0x2acc181831d0c71 0x3262cc85b080ef)) (q (w 0x241a001c95d0005 0x18aa08ac9090ace 0x2e4c5d041338bda 0x9e0cd8026826f) (w 0x19dc1028a590c9d 0x51e20d844e8273 0x2fe20d7c5c90409 0x194c65b42178b0a)))) (q (q (q (w 0xe40aa424f8d7a 0x97e02a8a5a82ab 0x29e2150c1850541 0x124c09442bd81c6) (w 0x26c12a812e85d7 0x1594428412f813e 0xea62b38ca685db 0xaa20dc57b1989)) (q (w 0x1bcc2d0402b80d6 0x2362ca808c80d7 0x272053c6f5014d 0x1bac1f8409d8016) (w 0x9e337802687e3 0x2bc2097c24d025d 0x15a43f9424d8646 0xafe2b482be889f))) (q (q (w 0x376335830b01b9 0xe7c1ce81bb0ba5 0xa3c10283cb06ba 0x2a3400382250352) (w 0x1b1432e84550a4e 0x19ac25482b30cae 0x3c618580f1055e 0x343a0ddc5631935)) (q (w 0xd0c66342258066 0x2761d9809c86bb 0x93206bc0d702dd 0x15cc03d416f8de6) (w 0x93633a8c4a80f7 0x50618580e50281 0xe762c085711221 0x1b0436186a3035d)))))) (q (q (q (q (q (w 0xe7e56386be835f 0xf2e6388c750bd5 0x5c2246cb2b1311 0x103c437411b8236) (w 0x19ac17b8a9c8927 0x134612581d085ef 0x146643180d1114d 0x225228fca751379)) (q (w 0x158444e45258f92 0x226a293c5f91136 0x14963e485250aee 0x151e57b8bf30c31) (w 0xe661cc83c106b5 0x32da1e0c57f118d 0x88628782170442 0x4e61058a270271))) (q (q (w 0x235a105c53708b1 0x241a2b0c5770ac2 0x15862b088d50ada 0x17d44ad8c531591) (w 0x250408a42038406 0x23642b388d6822b 0x26e449b82a48b2b 0x26e431142a58316)) (q (w 0x6e601881b88b43 0x25a22d3c4a91841 0x18dc50545b180ee 0x1cda2dec3d916ea) (w 0x15e42d045d5829e 0x17ae04b81748b43 0x122a122c2450409 0x122e26584350d2e)))) (q (q (q (w 0xb8e16e82e30ebd 0x16c459684a512ed 0x19a446683190cee 0x37c54745ed90f6) (w 0x12ce259875881bf 0xed22fcc57d0c21 0xf845bf435586aa 0xf8622f8981086e)) (q (w 0x2f5a21bc78f069d 0x24d230cc7ff081e 0xf844c0845b047e 0x13b21f0c93b129e) (w 0x116a276c3af0762 0x116222dc4cb086a 0x132c21a83e102aa 0x11dc46041559276))) (q (q (w 0x15262a48cd687c3 0x3144b6461f8316 0x188e33482a50f8e 0x5543bd814f13f1) (w 0x18fc14580130682 0x62c66b87c70552 0x20843918757102e 0x160c34288151276)) (q (w 0x1a8c2e4800282ab 0x5d2001c6c10d86 0x10c45e45018a02 0x193e33382168c73) (w 0x1122330c3e10c71 0x1104199444980ee 0x26843704441968a 0xed415584e112d2))))) (q (q (q (q (w 0xc8c61385c70cd2 0x199603989e48b8f 0x8862e085850441 0x19d633484a90005) (w 0xfbc1f6809d1831 0x1afc317864d0ca6 0xcdc4ae831f0b92 0x314152468d8be6)) (q (w 0x1a5e5d08338854b 0x1a6e18182f3063a 0x13dc4238411131d 0x186c1ac86e1096e) (w 0x172418e8441050a 0x19a4021869b168a 0x1a1c40f87db17fe 0x231c2f784791766))) (q (q (w 0x112446344418222 0x231a220c6690882 0x2c458844f78b8e 0x2c634f8c3b114a) (w 0x1724058831d0469 0x127c4b48b450936 0x2c6278866908ae 0x16144ce84530a51)) (q (w 0x8d633485c10a1e 0x114e0ff82010651 0x186e181831d1511 0x309234dc415109d) (w 0x2aa34ec6690952 0x2ae3348455018a 0x96298802508a9 0xbcc5598ba10611)))) (q (q (q (w 0x136626c8c1e8613 0x6ba35ac0ed0565 0xc8c61341af9566 0x165662f85948d77) (w 0xe7446c856b11ad 0xd0465f8b48873b 0x62c1768cd716ba 0x2aca1a0c50b0aee)) (q (w 0x171c22046d184e2 0x171e30388990883 0x1124303844111f9 0x2d7c3fe46df8cd2) (w 0x6ec40c8925047a 0xa240098b4f0e1e 0x335c154863f017e 0xef42d68b4505b6))) (q (q (w 0x62c0d982ed0a3a 0x1c8c36480430a16 0x24ec40b89371042 0x2fe34188150fde) (w 0x1b7c05f844111f5 0x2ecc30385ef0b8e 0x2c205fc6690892 0x2fc46080b189ee)) (q (w 0xc1433a40bf8c0e 0x10d42f283408367 0x22ec49281bb0c7e 0x181c35588cd0982) (w 0x1fbc49d88210e46 0x1a1440b8937102a 0x13e20ddc5ef1126 0x268c34e42ed82f2))))))) (q (q (q (q (q (q (w 0x2df46988861066e 0x21ec3038c6705da 0x253c46684571102 0x1a1440f87db102a) (w 0x1a32176c5ef1176 0x13d41da841116fa 0xb6c001849b094a 0x19a40d988c502aa)) (q (w 0x53440f87db0c0e 0x13042f786851126 0xbb40dd88bb119a 0xe46180bf0cc2) (w 0xe0018afd1149 0x252416d85ad0a91 0x1a7c0c586690d82 0x23343038440817f))) (q (q (w 0x55405888cc82ab 0xaac0d740b18c0e 0xe23c800282ab 0xfbc27e8aa706b1) (w 0xc2420083f30842 0x1c8c05583550b4e 0x170440f87db1042 0x267435086a30caa)) (q (w 0x28ec34786cf061e 0x13043448815129e 0x1f7c02d40ab8162 0x166419e862f114e) (w 0x88412780251742 0x170433482ff0606 0x1a8c32a8653133a 0x1b2c2ec80ab1476)))) (q (q (q (w 0x2c42608a3b0d1e 0x207c51b8815129e 0xc2415540258d12 0x176409b862e80b7) (w 0x16c61d868f0d96 0x2ae260805b8b82 0x2de05b8227002d 0x9427a840100b5)) (q (w 0x205440f894f0fb6 0x9605884c10d12 0x194c18182ff196d 0x16e2e08a3b133a) (w 0x1f6c27a84010155 0x1a1440a881f129e 0x942ae805b0982 0x9600186690162))) (q (q (w 0x224c055c2ff15c5 0x224c33f80aa8163 0x1ad45718892835f 0x19a40d78c3b0cae) (w 0x230400180250cfe 0x243c05f88c28007 0x208439182db0c3e 0x17a43448817126e)) (q (w 0x9644988a50b5a 0x21dc05fcb151771 0x21740be81791086 0x6be18282f31566) (w 0x5e442280bf10f1 0xbcc559885f02fa 0x187c46140bf860a 0x208439181b385b6))))) (q (q (q (q (w 0x17a43448817126e 0x77c0dc81d68377 0x1d840c38263182a 0x2ee443c41878622) (w 0x1db41d68751030e 0x21141178b15163e 0x22bc51e82f31566 0x16f444981bb1166)) (q (w 0x24dc410875709fa 0x16b440f87db102e 0x174c1e983c5076e 0x20544a7893b0452) (w 0x9426085e90d12 0x6bc0d980be804b 0x174c1e283d3004a 0x208439185ad0452))) (q (q (w 0x17a43448817126e 0x228c31188b8804b 0x7041c040bf921e 0x11e42d585530aa2) (w 0x27b4559889d030f 0x24220d7c457113e 0xb6c0dd86230c12 0x1f6c26084fd102e)) (q (w 0x6ce2f48689103e 0x6e616d86231185 0x6e43f181871565 0x130436585d9035e) (w 0x194c32a868f017e 0x944a486bd0c9a 0xb6c33f866908ae 0x1a2440a894f102e)))) (q (q (q (w 0x9600182ff0bd2 0x61e58a8099002d 0x13f40d7c8430802 0x15420ddc3af147a) (w 0x5c1f6841d0b56 0x210c04ccb150132 0x227442e81bb02fa 0x27b42d383031566)) (q (w 0x1f6c40a894f113e 0x6ee26083af103e 0xc0c55981871089 0x22cc20084150b4e) (w 0x207c3ed81b309fa 0x130436585d90376 0x195405f8815129e 0x1a7c35c82db102e))) (q (q (w 0x1934329868f0d46 0x1a2433483af0f96 0x21120d9c67f0bd2 0x2acc42f817d0132) (w 0x6e43f185a70606 0x1b2c2ec81bb0366 0xb6c33f80bf0982 0x1a2440a894f102e)) (q (w 0x1954329864d0bd2 0x1ae434f86a30d1e 0xbfc33483af0f96 0x21da012c003004a) (w 0x12dc27484f902f2 0x26619086010dc2 0x13e427a817d035d 0xc0c55980991526)))))) (q (q (q (q (q (w 0x115c155885d05e6 0x1b8204cc4a50952 0xc0c559831d0c02 0xa241178250817f) (w 0x62c66b8ab30c7a 0x2fc48788b9123a 0x12fc25c82db076a 0x208439184b70982)) (q (w 0x6be3448817126e 0xff41ac8b15002d 0xc0c17980bf09d2 0x251c06685d4802f) (w 0x5e4154863f0516 0x22e443a818b19ae 0xb6c1da8017121e 0x24ec41087230eae))) (q (q (w 0x1cda00bc689102a 0x251c009814f02ae 0xaa431f8a7d0516 0x6ce3e3818b19ae) (w 0xc0c17981871565 0x22cc20a8845030f 0x61c34d41b98802 0xed40dc81b31212)) (q (w 0x13e427a8401002e 0x1c8c3ab82db035e 0x253c49d88171042 0x1a2440f87db102a) (w 0x126c252809905fe 0x207c3ed80250952 0x5e00185e90d12 0x96449867f15c5)))) (q (q (q (w 0x5e33f80b1002d 0xe7a04cc6691a01 0x223a058c6690d3e 0x10540bc88591012) (w 0x13d4058891d10ea 0x31c24940b189f2 0x53c3c687170696 0xee431d8beb075a)) (q (w 0x16843d6851d0a42 0x12e425f89370316 0x2cbc261888510f2 0x26242d685d3043e) (w 0x20843ab88170086 0x17a434088151276 0x10544048858829f 0x115c0a7891d1102))) (q (q (w 0x174c18c8b24829f 0xc641c941af9312 0x6bc43a817d10b2 0x130c2f4814f1942) (w 0x207c3ed80b1004a 0x129425486690d02 0x2bf42f488930132 0x20544a78d1c804b)) (q (w 0x19a426085e90d02 0x2660018017004a 0x62c1dc8bed1165 0x253c49a851d0a36) (w 0x24242068bec8163 0x16b42e982070162 0x24d434786350d7e 0x13044a786cf13a2))))) (q (q (q (q (w 0x24dc3ed84f5136e 0x1a0440b8815103e 0x2642528afd0982 0x9444985e90cd2) (w 0x231a00bc003002e 0x11e445d40258006 0x1b82058c6190133 0x15fc30885d9099a)) (q (w 0x6be58a80b6829f 0x211c17986e118de 0x100420a83190bda 0x1a2440e8a6d029e) (w 0x12dc09584c30afe 0x23344a485ad0b9a 0x19fc05580b11a62 0xc00b8893004a))) (q (q (w 0x53e05f83b48163 0x207c3ed84f9096e 0x6ba0d9c57f0d12 0xed442c82f3012e) (w 0x100420a81b31102 0x207c3ed84f909fe 0x2ac2bf84570d12 0x2c4254849b094a)) (q (w 0x2c633f8893004a 0x6be27a840f0131 0x130c27983190395 0x25242d681af096e) (w 0x2074536881f0fb6 0x6ce466857f0d12 0x13a442d81871081 0x12942548401017e)))) (q (q (q (w 0x53c25b84f50556 0x126c22b817d02f2 0x207c3ed8d31094a 0x2a9a05fc57f0d12) (w 0x2540c3831f07de 0x5f40bc8859111e 0x21d41da82f31566 0x12a424d84a5017e)) (q (w 0x224c01280b10366 0x14ec33f88930156 0x1a1200bc8cd002e 0x5e46984025979a) (w 0x113c31b82be8157 0x334c021898e8163 0x231c342881f0fb6 0x872001c0170006))) (q (q (w 0x17bc4498ae31336 0x230433f80430006 0x5e27886fd0007 0x229205fca15103d) (w 0x13040b2414f81da 0x61e02e810e82cb 0x14c4296850f0b51 0x77c19e85ad0306)) (q (w 0x99402c81350c2e 0x2fc3404135870a 0x5c05fc8c7081e 0xc0b28043131e) (w 0x224c00b83c109e2 0x21d40bc888e8007 0x59614c887a802f 0x2e419d8ae70671))))))))) (q (q (q (q (q (q (q (q (w 0x5920d9c27f00da 0x30e41ac40ab8156 0x2ae37e82990156 0x59640f87db19d9) (w 0x2aa070c0e11149 0x2ae37e828113ce 0x100437e81b3108d 0x1f6c27e88c70822)) (q (w 0xc3408bd9103e 0x6cc05580028367 0x6ce67688c68157 0x2ae04c80ab017d) (w 0xe541c88011069d 0x6e625a8688817f 0x233443d86eb0531 0x2ac26184c10006))) (q (q (w 0x10c2b6898e8157 0xdcc11a41bb8156 0x1bf42ae8385105a 0x51c4ad81548383) (w 0x23140e088bb00e6 0x19a422b82810dfa 0x231c00180ab0aba 0x15f404c40038376)) (q (w 0x22ea001c0ab0006 0x237a055c8c70afa 0x23020a3c9170ada 0xea446f40038006) (w 0x6ee21c849682ab 0x2322001c4770005 0xd0c5d441c188f6 0x124425641cb8aea)))) (q (q (q (w 0x81e4f4868283bf 0x112a10fc5f31581 0xb9c514422193e2 0x8d62c08914844f) (w 0x1162127c3bd0b75 0x9465e083db0c76 0x70a108c6450421 0xa262a98551009a)) (q (w 0xa2e2e483030d85 0x1e8214cc34316cd 0x32155c3630bb2 0x12740dd42bf8206) (w 0xbb62b48cac8377 0xbce2fe837b18a9 0x742181c30312b9 0xa82184cd29009a))) (q (q (w 0x273434242a185ca 0x18e445f43418fae 0xd3e20981348697 0xdce3b087fb0b7d) (w 0xe1a1c9c4c10161 0x2cfc35983a98d26 0xea634a83a88773 0xf0621a84cb1249)) (q (w 0x193a1e2c5970a79 0x183c05f43fd8b82 0x1ba461d441d8b5e 0xf7c4cf44218d3e) (w 0xfe41ff8c7e886b 0x33ba21cc1750cf2 0x10cc22544418196 0x13d40ad8ca08893))))) (q (q (q (q (w 0x113e565844a82b7 0x18a249c4c709e9 0x24c2031c40f0396 0x299a0e5c33f0b66) (w 0x1a1440b897b127a 0x1a441788612892f 0xbc62d7855f0bb6 0x126e19a85030675)) (q (w 0x13d224ec81b0669 0x3152252c40f0972 0x194c35286a70272 0x1bc460f85f10b22) (w 0x117631b845c8273 0xbb2254c5811231 0xbb62178447141a 0xe9631b86350749))) (q (q (w 0x24f425ac5af1439 0xe9435744c7902e 0x3b60768bee89ef 0x146e38e8a63054d) (w 0x26e449e8a9119ad 0x26e449e81928a43 0x24dc4bc84468327 0x102c27f453b92f6)) (q (w 0x87e1bd821e8a7b 0xdee05d83f30165 0x2eba1e2c7010789 0x124409440498092) (w 0x12463aa868287e7 0x1c1a2a4c17d195d 0x2e2c3d3455f9742 0x166614081ec8b2f)))) (q (q (q (w 0xd065c1834109fd 0x2e522d0cb990ebd 0x26fc05a45a78982 0x25444a240b585e2) (w 0xce416d830f0d62 0x16bc05a82590676 0x95405140b58d22 0x95651786dc8147)) (q (w 0x255c40386351755 0x812178c5af0c22 0x18cc318822904a6 0x10bc5d842298596) (w 0x16f650084f48b57 0x2a121d2c3a519a9 0x16fe51c8abb04e2 0x98e2c082630c2d))) (q (q (w 0x30122e3c63b171d 0x2acc09b45c98cc6 0x19ec10f413784e2 0x17362e18088843f) (w 0x13fa051c3ff0145 0xc241c041b98372 0x1bcc60f43819a52 0x113e4ed844e87ff)) (q (w 0x4da075c41501d5 0x13341fd41378dfa 0x25405b43fb8cf2 0x19e428b40b784de) (w 0x1bac1fd45178dd6 0x138c33c8b5087f7 0xcfc22345d38bee 0x87e2c2821e8bab)))))) (q (q (q (q (q (w 0xe441cb803306e9 0x131420184f486eb 0x1abc0da8bb48bd3 0x205415d893d129e) (w 0x1a0456c8acd102e 0x19e45c641b58d22 0x17be25e899e8bdb 0x29722f9c2850175)) (q (w 0x17de1378b15150a 0x2f0a307c6f316e1 0x1a4411346118806 0x119423586e4844f) (w 0x8c1e6835a88cb 0x229c07288628047 0x9461ec8250879b 0x86e165821b0489))) (q (q (w 0x91658a831b1a21 0x117c22c863b02b9 0x2fc20aec7ef1276 0x27a450e431b8cde) (w 0x11ae21e8a1e87b3 0x298a298c0230a61 0x236a309ca5f01a2 0x12a62a388a10952)) (q (w 0x151e1a1883f0d11 0x57a120c4310481 0xec4275415f8576 0x323c1fe44eb875e) (w 0x61a1fec5c10112 0x2954159418781fe 0x1866157866f034a 0x24f450e83bb18f1)))) (q (q (q (w 0x1a0440f8a37102e 0x188e11f8bb48c3f 0x4640b946399256 0x193637986ba8233) (w 0xb3a327c6711349 0x1bf406442cf8c8a 0x10e627484388193 0x184a10dc21b0451)) (q (w 0x1bf402d422985ce 0x14ee1a1853a80b7 0x1072101c1ff0405 0x71c1a7441d8c1a) (w 0x4d62c08134869f 0xd2306c47d1059 0x2312029c19700a6 0x80c309c8bb0ada))) (q (q (w 0x107c2118053040a 0xce419d821b0596 0x32f42ae87050502 0x115c23e80ab0c1a) (w 0x1662029c0010886 0xc6c0cd8c8514b2 0xd442e642038a1e 0xb2e02188ca8437)) (q (w 0x18b42a982430511 0x1bc435284d88487 0x82e1058bb48513 0x17c41448bd51455) (w 0x7ba144c6f10aba 0xd6c003801d038a 0xd40cb86330846 0x2ecc2b082790b8a))))) (q (q (q (q (w 0x1bc42ae81ff0512 0xd63098000803b 0xe0441641c588fa 0x11f422b84db038a) (w 0x134451a41c58002 0x4e460f86e10a4a 0x71430986f10be2 0x11f40008443003a)) (q (w 0x76000847d0156 0x209cc7a50c81 0x66c16341c58156 0x766287866f03b2) (w 0x7be45d85831125 0x213cc5831175 0x16ea144c47d105a 0x31743fd8a1d18ca))) (q (q (w 0xa5c35442c78d22 0x43c03381d9114a 0x15742258443018a 0x3d44bd847d0002) (w 0x11642658139188a 0x338c4a7893b19f2 0x14c3428817102a 0xa2428985350d22)) (q (w 0x423e81ef085e 0x22ec00e836b119a 0x34ac342413988fa 0x7600e88cc8637) (w 0xb1c0f782031149 0x144c303855d0636 0x1a446718001127a 0x4e400e8685102e)))) (q (q (q (w 0x14c23e81c50512 0x430980431196 0xf74526401d88fa 0x13d4554823f0c12) (w 0x2122029cad9176a 0xd4c297413982fa 0x3a415741c58b12 0x170457d8c3a83df)) (q (w 0x90a101c6670dfa 0x15440d2819b0732 0x22410b850f0cf6 0x2d32144c66f0b0a) (w 0xf6c5da42c787be 0x8fc2a2431b87ba 0x138408d42398472 0xd4e3ce88a48237))) (q (q (w 0x66c642899303d9 0xdae0628a9883db 0x5d21ccc7011575 0x1bcc5b243db89d6) (w 0xf7e3228ba287bb 0x112c21884330151 0x63458440a988a2 0x6362bd863b1776)) (q (w 0x6d21a6caa30699 0x122c27c8acd025a 0x130440f87db139a 0x6d62608638825b) (w 0x107e20a817b09fd 0x1f6c27a82c50c29 0xb1640e8a6d103e 0xa621b2c36516f1))))))) (q (q (q (q (q (q (w 0x50a14cc4f70fd6 0xecc256442387a2 0x16ec5d6448b875e 0x85a256c7fb075a) (w 0x9441d642178cda 0x8c411b854484a3 0x13d41dd86ae89a3 0x12b63b084ac8777)) (q (w 0x5600880150921 0xe1a131c5b504c5 0x103c65044d98976 0x404191843889b7) (w 0x13ae1d989d88873 0x272297c3f919b1 0x2cc1e3842907de 0xfbe047805d0172))) (q (q (w 0x10a614880d91855 0x26bc05c83c7010d 0x2b82043c1ff04de 0x2a745d041ff8e02) (w 0xa0417f866b026e 0x166c1c481f4878f 0x162655b88a48713 0x22922ccc3071149)) (q (w 0x68415745cd990a 0xc1e18f895d060e 0x7ee54285f703f5 0x2e1a18fc29315ad) (w 0x1b341f2899f04c2 0x257408c42619256 0x280a08ccb1504f6 0x25ec1738a210c6e)))) (q (q (q (w 0xcea13dc4ff0faa 0x13aa1e3c2ff078e 0x13042d544eb89ba 0x18261de8bbc8b57) (w 0x664090c1211919 0x2c3c157460d855e 0xabe17f8b4512e2 0x2872133c07304cd)) (q (w 0x744774207840e 0xb9c227463391f2 0x14c0a882408cc3 0x2b6469784f90776) (w 0x20544a786910992 0x287410a881f0fb6 0x198e3408817127a 0x9c45d08a8515b5))) (q (q (w 0x28741dd80528cd3 0x4b449e894f0fb6 0xb8440b8815103e 0x1a44566868105d2) (w 0x4b60cf81ee80a7 0x67e56c84d51599 0x135623d84750695 0x128233ac6ef0b91)) (q (w 0x1f6c38088c719a6 0xbd42ec8c83107a 0x19d446685870a1e 0x172420b84d51196) (w 0x15d41d242f5954a 0x10bc25083a58b5e 0x161e0c58b0689ab 0x230c02184d51195))))) (q (q (q (q (w 0x2aac55288c705ea 0x23341df887a89ab 0xefe25b84c10986 0xb6c17f8b971195) (w 0x89e0be822685ff 0x16bc49b893d01e5 0x17261f9814281e7 0x253c31485d91901)) (q (w 0x111c66a87b10b5a 0x1a4445e8343085e 0x18a420083a68c53 0x1634552842f0982) (w 0x22f417a88c309aa 0x1540c642f5882e 0x15ec53a87ed072e 0x1c0417a418d8686))) (q (q (w 0x135429a859f09aa 0x232a17ac4a108f6 0x93626a82f5049a 0x50a107c039041d) (w 0x63441841df83be 0xe9417884f707ca 0x16042d7834300c6 0x30ac4524063881e)) (q (w 0x2541938172831b 0x12d42e383a482e7 0x138c4fb42f18b5e 0x15d417842f58bfa) (w 0x123c42942f18686 0xe9e3b28436874b 0x84e17282130d61 0x82e49d894f0415)))) (q (q (q (w 0x229221bc42f088d 0x285c66e42fd85fa 0x16bc2d980be891f 0x1bbc24e89aa896b) (w 0xbec158449d8646 0x12fc27a44d58342 0x4143854407880e 0x2b32082c32309ce)) (q (w 0x9044cf44f78cc6 0x85418981510636 0x1aa427c84f50776 0x24f43488a1d1256) (w 0xc4440f87db102e 0x13243428815129e 0xce4368833482a3 0x1aa45c482068483))) (q (q (w 0x131425d86910c3e 0x16e1fe805a8627 0x2292072c0e51149 0x18fc10942918522) (w 0x178c5a186148427 0xa2e37e828a8aeb 0x22922c0c3871439 0x1b1c4524195832a)) (q (w 0xac615888a48b1b 0x229215ac2b51149 0xbbc45242b38566 0xbee17d88a485df) (w 0x229206cc0d91149 0x19ac45240e981d2 0x171e33888a48b3f 0x22922f1c66f1149)))))) (q (q (q (q (q (w 0xa3c45241998332 0x66e0cd88a4851f 0x22920d0c1a11149 0xa540d541a5834a) (w 0xab615688a48357 0x2292185c30b1149 0x2be445245fd93ba 0x6600c88a48c53)) (q (w 0x2292331c8ab1149 0x2a74452466b8fd2 0x87610e88a48cdf 0x2292338cb0d1149) (w 0x1f3c452467595fe 0x1a4e5a388a48d1b 0x229234dc9711149 0x30744524405880a))) (q (q (w 0xb3616688a48d3b 0x2292350cc171149 0x253445246a39866 0x1ad661f88a48d63) (w 0x22922aac5551149 0x290445246b9979e 0x29e05388a48d77 0x229235ecb051149)) (q (w 0x2bc452407b80f6 0x22e04588a4815f 0x229224cc4991149 0x3bc452425b84b6) (w 0xc5618a88a481df 0x2292078c0f11149 0x9c4524347868e 0x5060a088a4804f)))) (q (q (q (w 0x229206ec0dd1149 0xa5428c42f785ee 0x3b607688a4852b 0x229228cc64f1149) (w 0x76445242cf859e 0x186630c88a483b3 0x2292144c2891149 0xf7c45241ed83da)) (q (w 0x7be0f788a487bf 0x2292306c60d1149 0x7fc45243c7878e 0xc1e18388a483ff) (w 0x2292096c12d1149 0x99c45244298852 0xbfe17f88a484cf 0x2292157c2af1149))) (q (q (w 0x1354452464f9586 0x23ac12688e689ab 0x15fc13284908d83 0x71628781c48923) (w 0x205c06982a30551 0x14b2151c8210e46 0xe5432381ad0556 0xcf40c185ad0c2a)) (q (w 0x754209834f03ba 0x99402c882b0922 0x15f41c286070cfe 0x207c51b88210eae) (w 0x71c3ff881d14da 0x38e071819083ab 0x197a0c8c9671769 0x822154c6a7051e))))) (q (q (q (q (w 0xb6c07942ab9822 0x1662079c5af0556 0x137436d40b7816e 0xd2a155c6790d4a) (w 0x194415a44138006 0x5e463942b58c86 0x15ee2bd853a8923 0x80418085c90295)) (q (w 0x26e44bd82208b93 0x8360c2820c8443 0xb5423681011795 0x1b0e37e82408cbf) (w 0xcc2363c0210109 0x15d426c426f84de 0x9041818aba89b3 0x16bc14c42418dfa))) (q (q (w 0x60c28d42998ad2 0xc2c07282b28607 0x1b462ae81f48617 0xad61ef82b504a9) (w 0x232a36dc2910565 0x43236ec86105ce 0xb9c38d410d84ba 0x1bcc18e83e88dbf)) (q (w 0xf661ec868487d3 0x1b8e26085db12e9 0x24ec3f788a908b1 0x116625f85dd06de) (w 0x253c49d84c11301 0x14e26080528dcf 0x1c4c5cc862313a1 0x17a43fb87f9170e)))) (q (q (q (w 0x132418845bb8b76 0x129e2538bb68c47 0xeec15d82150b75 0x1a4449586a907b2) (w 0x17e620785f88b77 0x1ba602e8103021d 0x1bb619f840b0721 0x3c38a8c970e5d)) (q (w 0x14f41cb84330262 0x2e1c19f840b1956 0xf641b682150152 0x12ec26286a90626) (w 0x28dc40b897b0ada 0x1a44402881f0fb6 0x2d0c1188ce4801f 0x1bc601680a887b3))) (q (q (w 0x12c401183c903bd 0xcc0698cc283bf 0x114458583750866 0x103c19f85d50dda) (w 0xdd622080a88067 0x14421e4c1990411 0x11ac236852306fe 0x12c41e784af087a)) (q (w 0x10bc2618538887b 0x4d432181d48883 0x2fa09ac1c70cfe 0x10663d384190f1a) (w 0xc6c2f284cf07c5 0x2b6218dc94f1276 0x18442f743e38992 0x29640f6446b89f2)))))))) (q (q (q (q (q (q (q (w 0x1d7a0f6c58b0b9a 0x287446644cf8f5e 0x5f413d45ef9196 0x77e0ef814a84f7) (w 0x184620a817d09fd 0x22f4376c01d117d 0xecc25746f59182 0x101415743af875e)) (q (w 0x7d444943b38b3e 0x1bee23888c08def 0x1bf410e46ff917e 0x167c24f82b28e17) (w 0x1a6c1e78b448e1b 0xaca1e7c59f093e 0x21d232dc6470cb6 0x1c4646f88590a92))) (q (q (w 0xd8c07e843f1625 0x103c52d800d09ea 0x822389c7db146e 0xaca38bc0e505fa) (w 0x2b3446182db0bc6 0x36414888cd0d72 0x11bc00688bd0b12 0x1c6645d889304f2)) (q (w 0x1c5c423854910c1 0x141238dc01b00ca 0x2b3446686790e26 0x18c461861905b6) (w 0x1c6445e80d9118e 0x22ec38d846f001a 0x1416449827900a2 0x186645d86b91185)))) (q (q (q (w 0x13d42ce865d1625 0x21843ed80e5015e 0x10444028549103e 0x9940e782348e27) (w 0x44c2ad88c70bb2 0x2182089c67b0a1e 0x2314389854905fa 0x22f442386190226)) (q (w 0x17401f80411176 0x9e4282810308de 0x1bfc45f84731126 0x44e2b788c4807f) (w 0x22fa096c2fb0259 0x100c054450588e6 0x3447388d7005a 0x273413c86808ab7))) (q (q (w 0x97425946198fae 0xf9c1f2824f062e 0x1fdc3c3875f02f2 0x1c543578ca109ea) (w 0x17a42018709000a 0x2a41a286370866 0x29b4228844b1826 0x20744e6897b127a)) (q (w 0x113c17482e1102e 0x31401688610d02 0x1ac445d86ff01ca 0x5d2002c61904f2) (w 0x93e04783ef065a 0x224c0a780051179 0x11bc45e40058a0a 0x103c16782c4862f))))) (q (q (q (q (w 0x50c0a5890907e6 0xcc401081a504b2 0xc742c482fd0e2e 0x5e426d42cf825a) (w 0xf9643588851212 0x231a1d2ca770749 0x21821f3c8bb081e 0x340bc8063059e)) (q (w 0x40c45d887b118e 0x13fc087810101fa 0x207c3ed858907ce 0xc5c34086791126) (w 0x21ea031c89304f2 0x237a167c8cd09ee 0xb3a219c87d09ee 0xc5c13c80631982))) (q (q (w 0x22fc01f8505000a 0x19c2002c8930dfe 0x221201fc8170686 0x18e487886b0922) (w 0x1a0445d803f1185 0xfe00288cb093e 0x10423684b709e9 0x40c40f810f0fb6)) (q (w 0xe94020c00d0d02 0x504385865d034a 0x39406e830b062a 0x69402040dd8b3e) (w 0x8242ce865d0522 0x1061d2849f0e1a 0x2a40be85e910b1 0x25ec3ed88611942)))) (q (q (q (w 0x22ec3408817103e 0x364006802d074a 0xfc06e80c501d2 0x1bfc45f80051196) (w 0x14465803f0082 0xf1a01fc8bf0dfe 0x232c01f80418dfa 0x5542ad403f800a)) (q (w 0x19ec4638617081e 0x1afc08185ad087a 0xa3c169800d0562 0x2c5406280e901b2) (w 0x8741d784ef04b2 0xeac1a986630676 0x110c24f859f09e2 0x2074536881712f6))) (q (q (w 0x218a06ec0410d02 0x22220a0c87d0922 0x504207886f0922 0x5543b88b6e82ab) (w 0x5c264887a82ab 0x1f6c0aa8ca109ea 0x3740208681103e 0x1bfc00288cb007e)) (q (w 0xa44386421d917e 0x6940f742d381b2 0x7c1e184268757 0x874080808f049e) (w 0x1ba402e844309e2 0xb4c24f83ab001a 0x232c01f80dd0082 0x7e45f86ff000a)))))) (q (q (q (q (q (w 0xb5415885230d89 0x1184233828f05ae 0x93c1968b1502da 0x40c2cf83ef011e) (w 0xb4c24f83ab001a 0x37400f821d0082 0x1446586ff09e2 0x21a00fc03f117e)) (q (w 0x1741f783290122 0x26bc1024007800e 0x4b40f78021010f 0xcc4003800d0032) (w 0x13c400f82f7162a 0x104169849f0dfe 0x7e00288cb007e 0x4b401080870661))) (q (q (w 0xa3c0068b150032 0x39418583150dd2 0x167c45f803f003e 0x1446582d3093e) (w 0xfe07888bc803f 0x2b92043c317117d 0x15743e48af700b6 0x224c0438473003e)) (q (w 0x14465846f0b3e 0x145c1cf401f917e 0x1a7c1e783f1084e 0x19e420286eb0d36) (w 0x167c24f846f003e 0x13c445f80051196 0x30415f40058dfe 0xa3c35382d9021e)))) (q (q (q (w 0xc74198899303ca 0xbf438b83c9032a 0x32cc372401f81ca 0xf7c2348599065e) (w 0x66403383c9063a 0x3f4081800d025a 0xe0a02dc08b0cf2 0x1b9423685ff0c02)) (q (w 0xd645e440878cf2 0xed2048c4b709ce 0x21c24a81250872 0x20c2e883d50122) (w 0xbec17785990656 0x1a8c21f84f10856 0x21e2398827001a 0x6540f2831d0661))) (q (q (w 0x1a341af80870412 0x17c033806d001a 0x7c258805b021e 0x384239808b0222) (w 0x152c288405b89e2 0x1a9c14786790552 0x2d84637804e810f 0x1b94043865908c6)) (q (w 0x48a027c6a70cf2 0x13a043c4e709ba 0xa3c15881e103ce 0xdf41bf8602809f) (w 0x1b94027864908da 0xa3c35382d9010e 0xcc44c982690b9a 0x197426a404f8cf2))))) (q (q (q (q (w 0x1342d2846d0bc6 0x6542fe81eb037e 0x19fc18e86d7065a 0xcbc119404d8cf2) (w 0x1340278599055a 0x364006810300be 0x11cc045805b01d2 0x9c413401f803e)) (q (w 0x1f5c4e686810aba 0x209a013c3a509fe 0xbec650859503da 0x7a013c3a5004e) (w 0x1bfc00288bf0b12 0x23bc51f88de803f 0x276c026cacb121e 0xb6c2ae859b159a))) (q (q (w 0x3a40cc83c91392 0x132027c4f101c2 0xba4554404d959a 0x10c419f8541167e) (w 0x2b7c435890f120e 0x25ec35c844b08a2 0x20543f78817127a 0x16840cf405b8d02)) (q (w 0xba464885b70bce 0x23944738a1d167e 0x1fbc02d88ef10ca 0x1a0440b893d102a) (w 0xb43bb8b0880b7 0x11443488b5519b6 0x235446b800d0896 0x36402d899911be)))) (q (q (q (w 0x13416d8209018a 0x205c40a897b129e 0x16442cd81ad0d02 0x13c14089c903d6) (w 0x38400f88bf08e6 0x16e37f84f1000a 0x18a043c14111bd 0x30bc04388bd0d72)) (q (w 0x25ec3ed804d05b6 0x18e3408817103e 0xa0402d81950336 0x22fc27880e108e6) (w 0x16e37f8005003e 0x15740fa819b1059 0x22fc239828100b6 0x2784087405b800a))) (q (q (w 0x7c027805b01ca 0x22fc00286ff08e6 0x13c02088ca809f 0x18c2438560809f) (w 0xcc40ca81e905a2 0xa042ce82090cb6 0x1a8c27880e108e6 0x208a02dc0d90d1a)) (q (w 0xbec031882505fe 0x384239828100b6 0x24606c868d09e2 0x26c42eb83d30295) (w 0x158465084010c5a 0x7a4102848704a6 0x190c3238331032a 0x163417e8717023a))))))) (q (q (q (q (w 0xa44351868d0122 0x11cc140800d01b2 0x14027806700be 0x232c37f801f117e) (w 0x30607280ee8123 0x16c17d882d00c5 0x38423982810d1a 0x36406088cb09e2)) (q (w 0x1bfc00f8091001a 0x13c033805f117e 0x5f412d4091800a 0x4e443140dd90d6) (w 0x20dc06e86b901df 0x1a3402d82fb00c6 0xa04060800d01b2 0x17c27880e108e6))) (q (q (w 0x233a02dc06d00ce 0xf8c43f40638866 0xc3c2b082cf11de 0xcc40ca81e9090e) (w 0x1c5c08e859d0cb6 0x364351868d05fa 0x24402d800d06b2 0x38423982811196)) (q (w 0x1b4033805f09e2 0x1bfc002801f009e 0x2f92027c041117e 0x127c1e4800d0206) (w 0x6fc2d2405b85a6 0x30bc0ca85fd03d6 0x384013409180be 0x306072835909e2)))) (q (q (q (w 0x13d429d8a87002d 0x21c0aa83e509fe 0x60c40b881f0fb6 0xa3c41382b10d02) (w 0xcc419d80070b9a 0x167c35580c104fe 0x39427880e1093e 0x1e16980e9001a)) (q (w 0x8b2043c27f07dd 0x6542e7866b0a62 0x127c2cf8c2f0122 0x23a457489148123) (w 0x17a43f240c191de 0x3bc06084510152 0x5d43028047085a 0x29b427a84b7013a))) (q (q (w 0x207c40e897b0fb6 0x1a040f081e7102e 0xa3c41382b1004e 0xcb44c982690b9a) (w 0x21c1d2809104b2 0xb40818007051a 0x31407480e5001a 0x127c169847300b6)) (w 0x19fc27880e10b3e 0xf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,139102516093015),(2,92367097610292),(3,628950013370469327161378218036),(4,117658348609669),(7,1416267481397000359887586179749392075603771438),(10,36573843276889027957301253),(11,9371657643955940237345),(12,103363288014900),(14,123703179010133),(15,140195853418548),(17,116561655931021),(18,544988887534469152),(21,76171182104311845520310405),(23,113945095813304383760269319),(25,3791573152993061268954940170891597545902514229),(26,1035937873578877013),(27,628947897750361596845895303334),(31,139098757693492),(32,16980516916),(33,16979255381),(34,113260906135695),(36,74357498236005667501834391),(38,6896648207698118955631483072348220),(39,132499272024116),(41,314474553374930040517197987869),(48,110510986133639),(49,5152256986356302003794390863847496),(52,110511455912069),(53,1148557009375527143),(59,140204712976573),(60,544992185599828041),(61,5460799262299486199860),(68,9003096605238333579460),(69,140754602500148),(70,1040442027324833961),(73,4686035998005988155421),(76,1744968),(80,67102983763327300746215558),(81,131402243891334),(82,1711436583045472316),(83,1148541612655280180),(85,131954818097257),(86,140754602557597),(87,125906028044340),(88,4685981958111276752969),(90,9445304991619027361893),(91,62871669742810541799383092),(95,6653432566578965862614287772098630),(96,61149640132426197591361095449895837744),(100,1139543212245459132),(106,85767611654165),(107,999920074226901139),(108,10000425012),(109,14295408774),(111,8117526762517597233299),(112,123159597883444),(113,7231862353554427674757),(114,10537312308),(116,10000310324),(117,12987016787982039621649),(118,117110606282804),(121,1032486727631527872911997567012),(123,140754602500253),(124,17249067120),(130,1148536113151058067),(132,314470925933311835585707646984),(134,111225344837137533896089641),(137,126451958226985),(138,1080990369707925609),(140,8191151593282797183118),(141,9408825870374541697174),(143,75564874335441879278280851),(144,614085967227608355171843866756),(150,11610923060),(151,609136323133382041685091147919),(153,633901773564598946642567602352),(154,4103783616181339118666511976066854768490127377),(155,139104396026033),(163,9371981927318366920809),(167,14295408692),(168,38388007003771790615314463),(173,106389936706580898015338527),(174,1022627332334852472087108960296),(175,4021673968383801278492),(176,9445881521099398504638),(177,61151911480016112704235382378603331625),(178,1697919188435976265),(183,9408947495606255083677),(185,9408839372927086575761),(192,93089354384378223936118804),(195,87421107708039),(198,1121499673254854708),(200,4686036011203483730014),(201,15385147540416294723620),(202,95119098552372),(204,92919806599220),(205,125905424130100),(207,6493825939826035982430),(208,125905692565556),(210,125905155432500),(211,11363757331797856657444),(213,1026915284114505781),(215,1585384174406869086),(217,1585399016740077641),(218,14093884498192760496175),(219,2140029502325107515398),(220,4464580493530641137696),(221,1148538315798208669),(224,1745016),(226,9003051565391755378821),(228,9408965504507206557855),(229,114860497212371975625351241),(231,24764162152),(232,1148550411634647206),(233,1080989263015518249),(234,609135714796201045502158250001),(236,574474002144062851230515363892),(239,5111721881338268821715183434104972),(241,761165517469425716),(246,1040457419548074036),(251,74357830281905344559308966),(253,66497893664223128965972104),(254,216057927548972),(255,136905372450868),(257,9335137994714465665188),(259,4686036011203349512248),(260,103365100077108),(261,1022576860456655824562393112658),(262,732893450322704619436090138632),(263,3136266277243238670357),(264,9039760383413524357277),(265,940927521757234838585204973613),(267,8892393620049025999012),(269,9003096602489420095689),(271,1085494519158989007),(272,15384967396431199903764),(274,3689691127350883926025),(275,38388006895683748143276049),(276,562996686424023069),(277,633901773527669423098173825172),(281,792729753027379335),(282,111225344864155832655675433),(284,13208337187766832455727),(285,79172421296209),(288,16980517023),(289,4990069521537040652818874308886696),(290,6530863560755663478926),(294,2040039),(295,42706317697559539180189311822365597831),(296,8276109586725004828985677803298892),(298,633902378359595187675495465104),(303,99136086609449551411879943),(304,519972560685230348484481522552444562128940),(305,111225787599515054718165033),(307,125907571646516),(311,104466222538897),(313,92919404068999),(316,109959283810345),(317,37782510914157413711192081),(324,596759038729724023150615363636),(325,139104395952301),(326,140750106206367),(327,12550823988),(328,12013690932),(330,7379400237759766896661),(332,4612194981816908292169),(336,93091900048575593386975273),(337,13909227870534435774469),(338,69291202203611430998818861072796524585),(341,1153061708313092311),(343,77078356151944172696404020),(345,1098981675118002228),(346,5192928280497422868791362279571508),(347,1157518019946799189),(350,990895282651799685),(352,140750106230943),(354,62645041934857467277418163357233053744),(355,1720444885033148487),(356,126035017979635242799374362),(357,8322211925),(358,981888633018662964),(361,16979746868),(369,1819487788119474205),(373,1004404982089474194),(374,34155954825252360547803204),(375,12685107252),(376,4686036006804833083465),(377,9408884439714182652111),(378,77380661434359820211380431),(380,139100905914525),(381,12684992564),(382,12684861492),(385,6087988541010844491796),(387,1031429328699818036),(388,1148550411634647175),(390,4686022487209387999264),(392,1720444882952609823),(393,172884214037719770796321564736345950699576),(396,12818825246),(397,124826276911211768623784006),(398,17114325164),(399,75564874335441878003196051),(402,9408839379524156366998),(416,7708157486397745231605784581177376),(419,9002857880369061068852),(420,136346421878869),(421,16980295892),(422,7708117872316525064977781128470532),(423,33618195383758859592642659868003948489212365709329),(425,140748159852596),(426,1031444175731146949),(427,87421107634308),(428,711654512695975969),(430,3800484190580992712745),(432,1157562008867946598),(434,99135754568063921825587208),(437,9126993941),(441,37480722248663321169739820),(442,119998431765570922264043526),(443,9003056068993060732965),(445,932341889620869256),(448,77077913371533560258347208),(451,37783101318059662709833774),(452,8892362064611037708434),(457,4685981958111478079561),(460,136905372434591),(462,1080990367828746281),(466,1080973871396167761),(467,30226466282644251840389124),(468,4612240023311276949550),(469,125906698936372),(470,224306412503116),(473,9408979023552828309556),(476,940872212958207061987766419485),(477,114860939934234693262360653),(479,1126036802550620247),(480,12618144960200965808201),(482,136905708413157),(484,846769648611401780),(485,2271904729128305565936462770585606),(486,900801843922632732),(492,945894393560854487196821233711),(493,628941247699001404818113872014),(494,9408924972660920287408),(496,1744992),(499,131954817900625),(500,1148550408748499113),(501,15237582624165011775561),(503,594278926082371301625245606023),(505,995397782834733202),(507,41875631369449486008200261808541991044),(509,1148557008570081487),(510,626471413245770012429454573768),(511,1148555360108077278),(515,1585329197751656527),(521,139102583201879),(523,2039904),(524,3657474676341395199519452376469016105456287760),(525,107598198429891477224464425),(526,54504919637412299927791182603600052273),(527,1585329197751197713),(528,1148557009375502524),(529,8154384221867863130260),(530,8892253978219175354504),(532,136901815328820),(534,1071984270166769830),(538,28715308972093318854197292),(539,186922815889476),(544,3579060210201847390228),(548,186922681139219),(550,136905304703072),(553,139650795937950),(556,124825760307802113252712527),(557,1540300897656692758),(558,1540298698364862486),(562,9408965508355027689662),(565,7139648363825293411549548904710175),(580,5172633493308612027649046307135638),(581,1135030266232471759),(582,77380661434362020106969276),(583,38388006967746292936851536),(585,1585320400517718047),(587,4612231013361632346132),(588,139103321620532),(589,140750106345637),(590,1148555910400827551),(591,16980090932),(592,2039880),(593,3800484194429417726025),(594,12987016787981838770249),(595,7859236316688510255249),(596,1117024662406365289),(597,139103053660317),(598,7707625168251068755515595341283372),(600,1135030266232471708),(602,54504919637412299927881258994663759942),(611,1697926886896574565),(614,140204712960191),(615,122115527869582896510910508),(616,13208337187766832341039),(619,38084668604606074516504606),(620,34897455101276050864775675744620078784522104717370),(621,4464621029776719159328),(623,1139531116677685405),(629,77380661402831324217827543),(630,1008928926440464542),(635,38388007003775639711555615),(637,12617900199),(640,9482639868267144069262),(641,105015844151461),(643,33853944789819433645621292),(646,34155954870293305093668937),(650,38388006967742993730805780),(651,9408979025751919280343),(652,117110606028852),(653,4612068857384620294164),(655,128452537766629506290098193),(656,126035128835740070322806825),(658,1026930677478531177),(659,1035953269896061033),(662,1062977070777794724),(663,126457260597391),(665,17249017982),(668,3579091735399373602836),(669,15385052987366054633508),(670,1585320400316342304),(671,108202919607636519910301769),(675,36573991008492346086596664),(676,4464580493530171154449),(678,31133566489239492302766102),(679,9445818464106941358256),(682,125905423982644),(684,905310946209185924),(687,77682855991272829500211377),(688,1035953272043544681),(698,945897415875457571913156132911),(701,15385039467770273931300),(704,940872817863856748068170317870),(707,126035128867289459990110249),(708,17114734644),(713,99136086609449551411879953),(714,1080990367828877417),(715,14611532742961077518396),(716,12685000756),(718,135802303709236),(719,16980549684),(723,4686035998007800332320),(725,4685909891720541372436),(728,1148557009576845532),(733,4259959620605676836575332649299982352187465784),(734,4612235510914549940284),(735,140753662894237),(739,16443416628),(740,6383285104566225485964),(742,125906632122420),(745,1148557009375387855),(746,1531270608053706825),(753,16443547700),(756,1585336894332985417),(757,8191286718314182787217),(758,1148550411030552748),(759,208924256993388),(761,1085481869137510536),(763,8117364616987958976652),(764,111225640025578960065405001),(765,125355600846953),(766,1044930232648269876),(772,33853944789817235360546820),(774,5030592243528567731141636172972084),(775,1148550411634589886),(776,1585329197751181329),(777,126457259958377),(781,1148557009711145149),(783,38388007003775638369280070),(785,1720444883153936415),(788,140753663008820),(793,9371959417022582866041),(796,1720444885033271343),(800,1878068121400131634),(806,140203907473567),(807,140754602303540),(813,124807187431476),(815,4990076945549982334363380362035355),(816,37783396443444093468778516),(817,140750240227380),(818,132504641413286),(820,8892321532763476041876),(823,9003038032051945406516),(826,7896012694752540540980),(830,61147003104704681136616215439278194764),(838,1031417233333706804),(841,968343197439623220),(843,140753663148218),(846,1031427680103465012),(848,1153024869102944308),(852,563017031751270456),(858,120956816408628),(860,4612231009513341788212),(861,140204444549172),(862,1026941672595103796),(864,116556286443604),(865,16980517054),(867,918828893057712269),(872,792726454156722281),(877,1098981673104728116),(878,138548934582325),(879,15385147538217069944852),(880,1153061708313116862),(881,38388006967746292936794144),(883,15237582622516415488022),(886,123709420413013),(888,12544394002806669385748),(890,117661972242528),(891,1044931881580167208),(893,1761376),(895,786518),(902,139100167503924),(903,218254266122244),(904,628933992003986649728565444705),(907,11007139892),(912,4685909891720541683732),(913,3547445),(919,1918587496001439842308),(930,3318049),(931,3350817),(939,3547433),(942,217707194990636),(943,222105241501740),(944,224854020571180),(947,216060075294796),(948,4132331908230449299472),(950,222657145061452),(953,13909227868335211053076),(956,15385134048311459332122),(966,3252549),(971,38386900045993434027507756),(975,572025878461530172),(979,217709342736460),(983,1711436585125765173),(986,3449173),(988,208924055150717),(990,108202919607636519171989542),(992,314474552673922235021151223861),(994,3514711),(1004,34156213156237183216386080),(1005,3514721),(1006,17248821368),(1011,1026918033095172228),(1015,3383655),(1026,206716307038281),(1033,131956697145449),(1043,1080989268317249641),(1046,125357748330601),(1050,1148553161084879025),(1088,1144031963700273247),(1128,126459139006569),(1145,4464580493531580456989),(1162,111225344864159682557190192),(1170,12618036868861838114889),(1172,131956831363177),(1173,1720444885033271358),(1174,1540282755446382614),(1175,779213455781740692),(1177,4612194980716322824228),(1179,3416421),(1180,108313439240333),(1181,3383639),(1182,3416445),(1183,140749300940957),(1185,4686036004055785652256),(1189,186922815889428),(1191,3383679),(1193,10671546500),(1198,12819202207),(1199,13208364209916567396422),(1200,16710795336),(1201,8053751880),(1207,1148505326489878670),(1209,3579091736498884837398),(1210,4686036005155297280032),(1212,107598235323379625314820132),(1213,3416405),(1215,3579091736498885148704),(1222,1646676),(1225,12483698857),(1229,9999908916),(1230,9445872508951536042172),(1231,3320765255823988736044),(1238,1153061704957296812),(1239,860283745827127432),(1241,31131979875570177766735876),(1242,121510330744989),(1245,139104395829405),(1249,3579051200253008281620),(1250,3514709),(1252,1085495064887853192),(1254,3449209),(1256,1720444883154198590),(1264,14429642884),(1265,954846142989500446),(1267,140754468339869),(1269,10537312390),(1270,14093884496544566927454),(1271,1157562007659987028),(1273,3449175),(1274,314473646385412919117069566022),(1283,178676679950412),(1285,12618144956902162448454),(1287,16712114228),(1288,37480722248671019093557292),(1293,732891939054749636707565772838),(1294,208915733127276),(1296,1531270608053510173),(1297,140750240481341),(1298,131956697178221),(1302,4685909891720340357152),(1304,31435797944143150066507784),(1305,1607853794636169276),(1306,140204578291884),(1307,3514697),(1308,140749300818077),(1315,14021056788617746677780),(1318,33854018585804027250196524),(1319,125357748035653),(1320,1711436586065436741),(1321,8892393620595224207441),(1323,1878069769795043388),(1325,99136086609449551411879944),(1328,99136086640987943144570948),(1330,4612235516961259929620),(1334,3481969),(1337,126033652947593186630729748),(1338,3481929),(1341,8560320698775009263749),(1343,77078245480485829578571935),(1345,12618144956902162473030),(1346,12685000861),(1357,4686035991410395021332),(1360,4686035998005518393373),(1362,2039894),(1364,38387490413869084560539692),(1367,124825428261900238379884582),(1370,3800421139085892173844),(1380,71939646596761015184359593),(1381,563016480854794300),(1382,572025880273813564),(1385,42374213577183543791396743290506854422),(1387,75564874335441879278280861),(1388,4686036011203080994878),(1391,544992736160948244),(1395,139101040255119),(1408,14093884498192089202719),(1409,125355601207437),(1411,15385147566807795408932),(1412,3136320334185749331972),(1418,12483698833),(1419,12617908287),(1421,1585320401255530527),(1423,1585336894333083680),(1424,9408979020803647135934),(1428,140204712845471),(1436,15385147569556574478372),(1438,208915598377019),(1439,208915598368797),(1440,9408965508355497582782),(1445,1148550408748531871),(1449,208915598286893),(1451,13208337187768711176199),(1452,13208337187768912715823),(1461,17247993968),(1465,122609975935006),(1467,114861087508177387602190381),(1469,140203907219615),(1470,11879186448),(1472,1720444884026376251),(1475,33853944789827131569438764),(1477,208915598630972),(1480,1148550411634450633),(1484,1824027674583752780),(1485,1783495277937418316),(1488,16174760113),(1490,9076798001593969721415),(1494,208915598770267),(1495,74357498236005667501834374),(1497,1035937876733272169),(1498,1720444885033402462),(1506,42374132388109497791104689175079125030),(1507,23690420328),(1508,544992736026804256),(1512,140203907670193),(1516,4464621025928227135520),(1518,1148557009711120574),(1519,206716307120201),(1520,13208377720165357969481),(1521,140754602655916),(1523,4464575992129231691817),(1542,104466222629009),(1545,1531279404348022804),(1549,12987016787982039638033),(1558,1044931881915957383),(1559,103365905580191),(1560,193528073035870),(1564,140750106206353),(1566,1585320400987086877),(1568,544992735221399620),(1574,36573732668496475066900521),(1577,963883583378350217),(1582,1842018980395655174),(1585,1711437685778194461),(1586,1711436586065240109),(1587,12986944728737324982289),(1590,15385147538217070116909),(1597,1153061705090981983),(1601,14093884498193632993367),(1605,1693419987928547369),(1606,74961665921338910543364244),(1616,544992736026689568),(1621,15385147574503101579341),(1629,1148557009174192318),(1630,15100870713),(1632,118208171507848),(1636,1711437685778645052),(1638,886468435344661454830715985993),(1640,1585336894333050960),(1641,12987079847173117632585),(1642,37783433354955437638303817),(1647,13577312605488242360365),(1648,1711436586065731661),(1650,13208422760010325221414),(1651,99135754491495030974652433),(1653,13208337187768711503919),(1654,1585329197751713865),(1660,115465033918169381509677135),(1684,1148550411634647238),(1687,1720444882952626235),(1688,16980090908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae448784f71109 0x79c01b40278182 0x39438b865b03c2 0x9fc33d8ca106b2) (w 0x264c177828d04d2 0x19fc27880070e0e 0xdc0e78026806f 0xe94146882700c6)) (q (w 0x264c13f82ef0b9a 0x232c33f870704b2 0x9e27880e1000e 0x25ec02682db0675) (w 0x3844138681102e 0x5c235403789e2 0x16d41a98063111e 0x247438886950b66))) (q (q (w 0x1f6c56686b30d6e 0x1a0440b881f127a 0x165433f84f10e0e 0xbec2cc81ed045e) (w 0x66c38b833b05b6 0x1c1c0708027006e 0x1c465867f09e2 0x1400f804f08e6)) (q (w 0x2322002c6ff117e 0x1645f800508ea 0x1e2aa819b0711 0x140a00bc24f06a5) (w 0x7e19d8335051e 0x1b6a013c717015e 0x5c42a403781b2 0x12dc0bc817d1116)))) (q (q (q (w 0x103c2788ced09fe 0x13e200bc8711232 0x24b2023c53d09ae 0x3fc030404d81ea) (w 0x115c0068483009f 0x1862608ad880b7 0x233423c85251182 0x1414888c900b6)) (q (w 0xcc418781a1025a 0x232c1048c2f032a 0x1f9c02d80ed0006 0x183202dc209000a) (w 0x18e002845701c2 0x2e8438380030905 0xacc6178335051e 0x16c2f181a1060e))) (q (q (w 0x18c104800508ae 0x21e28c848280b7 0x23ba02dc55900b5 0x149c00088e300c2) (w 0xe8c1988baf061e 0x178c08787e70736 0xdc07d80871196 0x16c005851905a6)) (q (w 0x1674104800508ae 0x219201bc0630cb6 0x447188ef00a6 0x188412182110a4e) (w 0x2e8431386250c3a 0x142cf88cb0e0e 0xd2c3834053866a 0x11e4029866f1742))))) (q (q (q (q (w 0x14e19a800508ae 0x171c001866f0abd 0x30bc19a80530906 0xdc09683ab12ba) (w 0x196c2ce800508ae 0xaca01bc8c900c6 0x23a2029c6450cae 0x202dc8e500f6)) (q (w 0x231a043c05b1026 0x6541f4409180f6 0x42bc88c71126 0x2742c488e8813b) (w 0x21a04ec8c3000a 0x824002809d0c0e 0x178c38688cb01da 0x634464409d8566))) (q (q (w 0x50c1f986bc8153 0x2324377849a8183 0x2a610480a9051e 0x2460d080911185) (w 0x1624070869d010d 0x3760548005014e 0x212443e87db1835 0x1a045ec881f08f2)) (q (w 0x15fc00088bd06b2 0xc74102826f1182 0x1405385890122 0x824054809d051e) (w 0x12dc46380dd1126 0x1674048831d0dca 0x1624054820900a6 0x24bc58a86c681bb)))) (q (q (q (w 0x13b417583310286 0x1722077c49b0dae 0x3bc372831d0446 0x14c2ce800508ae) (w 0xa441478209014e 0x2f72077c0a9013a 0xc72078c2af099a 0x162407888cb0122)) (q (w 0x824054809d0c96 0x3bc06e40fd8b3a 0x192c2c480f11196 0x3762ce80a9013a) (w 0x18dc49e8a250d5d 0x74c3408ad3102e 0x3d407f800d0756 0xa44002812712de))) (q (q (w 0x29fc32580f11196 0x91c44980530b3a 0x29c0318219050e 0x82460685890cfe) (w 0xcc4054809d051e 0x43a077c0fd01ba 0x2c0c00c814302ce 0xd5422a40f18352)) (q (w 0x340278483136a 0x86407780f10756 0x18c1988a7f09d2 0x115c07e86e501ba) (w 0x29c029859d000a 0x1974325867f0412 0x13e054809d0522 0x230443d841f108d)))))) (q (q (q (q (q (w 0x814124833080c7 0x13c054809d051e 0x13c10c8330809f 0x244465404f8412) (w 0x13c18e81a10766 0x8242ce80a90b12 0x1400188bc809f 0x238c1c989628123)) (q (w 0x2440e080050d82 0x14165804f119a 0x11ec474409d9196 0xb2c048809d1232) (w 0x2312048c0051196 0xe4c464809d849a 0x5e437140a7800a 0x274240887d10c6))) (q (q (w 0x230405388c9000a 0x24402788c7119a 0x29c03d88c2814f 0xaca03dc091118e) (w 0x1c1c03d85e3003e 0x24435580a70cfe 0x21203dc04f0412 0x8458183d11872)) (q (w 0x1a8410086b50286 0x8610480270936 0x3427d868b1859 0x841e483471326) (w 0x6341478429141e 0x82458180c0804f 0x4a421186b4810b 0x11ec34583f70762)))) (q (q (q (w 0x9c04283ab0902 0x283c0c68429051e 0x84027865b0e0e 0x10c01f402180f6) (w 0x86002807b0042 0x232427884570de9 0x11dc23f8027800a 0x9a010c021007f)) (q (w 0x47a013c18d01da 0x30bc00689930522 0x6541e4827312ba 0x14e010820900a6) (w 0x1a0c47484c711c9 0x1ee22b801d0c66 0x23ac48582f111b5 0x12a403d89191242))) (q (q (w 0xdc2f18cbd08fa 0x63407682b31196 0x8402780050e1a 0x16bc66a407b80a6) (w 0x242c46d8691085e 0x1448c892111d6 0x23940798816810b 0x21400e868311d2)) (q (w 0x12644658cbd0306 0x14c254804f000a 0x1ec147849b0e06 0x26c28040858412) (w 0xc1c006820501fe 0x126c14883ab0342 0x84104807b051e 0x24423e80848123))))) (q (q (q (q (w 0x2ce4463408588ee 0x24649687bf1186 0x258447183930d81 0x26e33f88cd11d2) (w 0x130448e893311bd 0x23f42a688d2814f 0x3d44618091014e 0x60c1d58019021e)) (q (w 0xa3c24d86f91196 0x14c449824d073a 0x1ec240847b0136 0x13c0428021006e) (w 0x42200cc0050412 0x23f4469884d04ca 0xfda048c8ff120a 0x1282053c30707b6))) (q (q (w 0xe9405388c31462 0x43c028803d0122 0x6400680ff030e 0xe7423d868b0136) (w 0xdc12686f90902 0xa3c148849b010a 0x14c449807b0c96 0x196c00284570042)) (q (w 0xda00cc04f0412 0x8600c804f0732 0x23142b880611191 0x16140fb403d9176) (w 0x6a427d88c1007a 0xcc418784530652 0x2334449828f1742 0x115c24180e101da)))) (q (q (q (w 0x232c027865b0b3a 0x6c01080190082 0x7a00dc0050412 0x12200fc18d0e02) (w 0x114c01e81a90b0a 0x2e840258331061e 0xa3c33a80091182 0x38407688cd1126)) (q (w 0x7c00d810f0906 0x115c02088cb0042 0x82432d859d000a 0xc3200dc019009e) (w 0x134646401f8d22 0x115c367883b13e6 0x38445e8b170d22 0x1422b88810502))) (q (q (w 0x6c24080371182 0x1c3a010c04f0032 0x57c01c875d019e 0x2f410a823f0576) (w 0x25d42d38a2d12e6 0x10bc00f85ab1286 0x1f9c0048068807b 0xa141478359015e)) (q (w 0x10600284571742 0x4c09880390e5d 0x1acc4968a83017a 0x24f44f9894b086e) (w 0x1b3c41c883b12f6 0xf40208331061e 0x844c68691000a 0xdc46088810412))))))) (q (q (q (q (q (q (w 0x13c00c801b0902 0x13c466800508ae 0x232c23c834a8027 0x1422b801b0026) (w 0x126c14780268027 0x82400c80130e0a 0x42c484a88027 0x66002808b1192)) (q (w 0x12dc46083a50b79 0x92412a86e10d1e 0xbbc16d8271162a 0xbec18e85990ce6) (w 0xfc24f88cb0672 0x4c17d8019063a 0x6435d855d03c6 0x4540004019800a))) (q (q (w 0x14133808d1192 0x6e24082ef05f6 0x224c1a4857f1191 0x1424088c70036) (w 0xbec18e83388037 0x6400d8ba10043 0x230200cc01305de 0x4a00dc57f1792)) (q (w 0x5dc42640218042 0x9e1ac888310d2 0x11ec464801b118d 0xfc17e8027117a) (w 0x264c58a85891126 0x92437084b705de 0x6418e85990042 0xee200dc01305f6)))) (q (q (q (w 0x218401bc6b7080e 0x205c40f893d0fb6 0x15fc460803d8d02 0xbf416d8005118e) (w 0x8bc01f849f1196 0x11ec46480130b32 0xbbc4c985891126 0xf52020c0130042)) (q (w 0x2c03a83510742 0x278c087816d059a 0x16bc47281a50106 0x1f5449e86b70b5a) (w 0x12c442588e901d6 0xed402088e310ca 0x6c0a684e109d2 0x91c15a86e1096e))) (q (q (w 0x844c98b150492 0x642cc831d0b12 0xbbc17d82fd05b6 0xfc009849f1196) (w 0x662bf80008017 0x16f200dc03f1181 0x233434884c10476 0x232c16d80050036)) (q (w 0x86009800b093e 0x115c440879f1199 0x198c020c30f1182 0xb6c002802106a6) (w 0xfc009849f1196 0x10419c40218016 0x232c16d88c7050a 0x2c01f8013093e))))) (q (q (q (q (w 0x1061a980050042 0x126463895d0d2d 0x12e4ae81ff118d 0x4c17782fb0091) (w 0xb6c2d340218042 0x2334002849f1196 0x84013800b1182 0x4c17e803f0082)) (q (w 0x1a3411981068017 0x38464680870336 0x127c465800508ae 0x1664377832f007e) (w 0x86009800b0de6 0x224c463857f0079 0x232c17e82db0042 0x8bc002801b093e))) (q (q (w 0x4c00586f30b32 0x8600586ef1192 0x2334430809310f5 0xbf416d801b0042) (w 0x6e009849f1196 0xd8c29b8ac911cd 0x1b9c496845f0bb2 0x1acc2ae88291276)) (q (w 0x38464680f5159a 0xbbc17d82db08ae 0x19fc2608691007e 0x14009849f1196) (w 0x211c20080b68043 0x178c0be8cd10436 0x230c43088c50fb6 0x15bc2bc88331176)))) (q (q (q (w 0x169c56686b30b06 0x224c34882fd05b6 0x232c33f87070042 0x4c005803f093e) (w 0x8600286c90036 0x12c2de840f1175 0x1a4417d82db0902 0x127c46580050982)) (q (w 0x4c00d80211192 0x340cc81f48043 0x78a013c0fb0216 0xd8448e88df0ad2) (w 0x1bbc380848113de 0x23aa01ec005049a 0xac2ae81e300b6 0x232c0908483004e))) (q (q (w 0x4c005832f093e 0x38400d8c8d04e6 0x9e01f800508ae 0x78c03381990da1) (w 0x9c37988ef12a6 0x115c070803d191a 0x2c197803f000a 0xda00dc01b0026)) (q (w 0x205c40f893d0fb6 0x8bc07c857f0d02 0x8400d88930b32 0xb6c24f88cb0016) (w 0x8446680050026 0x232400982fd10c2 0x230400580210a66 0x4e4cd800b807e)))))) (q (q (q (q (q (w 0x6e1c284a11191 0x1400d856f0001 0x2c0a788bd1126 0x6c46881e28043) (w 0x99c29a80050026 0x198c423401b8042 0x78c44983190b26 0x103c3db844114ea)) (q (w 0x862b483691296 0x224c3db851f1099 0x24140f1894b0c9e 0x3141b485690042) (w 0x2c01f80050026 0x9e3ea86108043 0x112c327897b1092 0x841e688df11a6))) (q (q (w 0x4c217800b018a 0x8601f80050036 0xcd44a7830f04c1 0xb843d884cb0b66) (w 0x2c453282db05d2 0x21a44698a9b1296 0x8434880b50a2a 0x10bc00580e5018a)) (q (w 0x1400d80130596 0x8e41304021807e 0x16cc3cb87ef129e 0xba417087b10996) (w 0x2c42b4829914ca 0x234c54d894b06d2 0x10bc348851510d2 0x2cfc3b0402b8596)))) (q (q (q (w 0xeb44498263021a 0xadc5368833067e 0x271417684b9097e 0x103c28685690f6e) (w 0x241443a88df1296 0xb2c21786ef0056 0x2c07280c50042 0x14009801b007e)) (q (w 0x7fc314895c8043 0x249426988830057 0x23fc4a587b11276 0x10bc00580c50e42) (w 0x12841b4803f0026 0x241201bc0050042 0x8401f844d0b12 0x214c1d28ce6807b))) (q (q (w 0x193c2c4855d1126 0x29d41b486bb0116 0x2c062894b0f6e 0x6c00980210942) (w 0x10601b803d000a 0x104447802b1239 0x1ec449d89250986 0x31401b803d1296)) (q (w 0x14009842f0016 0x2472015c0210942 0x1c0437788ff0e42 0x8425083690056) (w 0x4c01f800b018a 0x51c0004021800a 0x446d402b9242 0x1c8426083690416))))) (q (q (q (q (w 0x252c3d8842f0596 0x17c0cd89c8806f 0x15742ca85611766 0x1446d800d0002) (w 0x14d400580d901d2 0xf601080130036 0x5c4858281000d 0x15b42b18893001a)) (q (w 0x6c06c80e90ae2 0x252c4bd87d50042 0x4c01e8ab501ea 0x1400580c501ca) (w 0x342c48016800f 0x2ad407a80070002 0x25ec3ea80370056 0x39407480c51296))) (q (q (w 0x4c29a800b01b2 0xf401080050036 0x1c03c8900800f 0xfc0098021007a) (w 0x6fc4834007800a 0xa044e481f30336 0x209a009c05f000e 0x224c009859503b2)) (q (w 0xe142bb8583001a 0x2c06c814f01d2 0x9c42740138aba 0x30b4225827f12f6) (w 0x7b40df886b11f6 0x10bc00580e5018a 0x224c02f85fd003a 0x241a00bc0050032)))) (q (q (q (w 0x224c00b859504ce 0x3446380190ae6 0x1c00580d901d2 0x231200bc0050aba) (w 0x6fc332401b800e 0x16b45be8a528043 0x16ac0be8c8319a2 0x218469488cd0bde)) (q (w 0x253c3ea88330bf6 0x252c3d8897b138a 0x181c2ae82cb0086 0x3141bc80211182) (w 0x1400e800b01ca 0x224a00bc0170036 0x5c45d401b80be 0x364074800d0026))) (q (q (w 0x141a488c90016 0x274005814f117a 0x12743704005800e 0x1e1df887b0632) (w 0x130c25b86ef0d92 0x128404e842f0a1a 0x19cc1e288c68017 0x224c07b88608027)) (q (w 0x4c37788c306ba 0x12dc26180068027 0x112c3d8893b124a 0x14005801301a2) (w 0x27437786c9085e 0x2182003c4170942 0xe14250400b815a 0x23141c988cc8027)))))))) (q (q (q (q (q (q (q (w 0x141a00bc007049a 0x188c3578c65036a 0x21ec49e8cab107a 0x24942df87bf0f8a) (w 0x10bc46288c70946 0x5c46684c10d22 0x105c003824d000a 0x4e00988611176)) (q (w 0x24f43ca834d086d 0x20e42068c5d12f6 0x27d44f6848f06e2 0x1304348842f0726) (w 0x934462851501a6 0x5e0038005119a 0x17a40da8d2f0959 0x1f4c41e86b318ca))) (q (q (w 0x24ec3e2893d1956 0x130450584a30f7e 0x247448883690d22 0x1412680170942) (w 0x4c3808007085e 0x4e00987031182 0x344173842f1535 0x1c46680050026)) (q (w 0xb2c5524007954a 0x1e23d88bd000e 0x224a009c2e70d6d 0xfb4318401783e2) (w 0x34a42f8838117a2 0xffa010c5850de6 0xed427182f30ca6 0xae13e822c804f)))) (q (q (q (w 0x123201bc6f31359 0x104c45f403d8d3e 0x2cc03f895c807f 0x174047824502ea) (w 0x35c18282bd001a 0x1744d740418202 0x5240a282f913d6 0xcc2024c08102d2)) (q (w 0x20402483050bee 0x10426f84e5076a 0xd2c01f81c08083 0x168c44940418082) (w 0x12e33c84ea8093 0x38a026c67705e9 0x1f04165404f80ca 0x16e33383fc80a7))) (q (q (w 0x43202ec69f0a2d 0x15dc2a3405f8ad6 0x19611b83d880c3 0x92034c4850769) (w 0x1c464402582f2 0x1d61b7831a800f 0x224a03cc5b30839 0x9dc449407b84ea)) (q (w 0x20e13488928103 0x224a042c27f1125 0x162c44940878502 0x2362c888928117) (w 0x224a048c2831125 0x9b4449409383c2 0x27613588928137 0x224a036c06d1125))))) (q (q (q (q (w 0x1cc449407180e2 0x19e033889280e7 0x224a053c1bd1125 0x65c44940a9837e) (w 0x2c60ce8892815f 0x224a05ac1eb1125 0x71c0e140b783e6 0x3060e385a8817b)) (q (w 0x4d2067c607069d 0x83466440d98c0e 0xae400240dd85ca 0x179c67586cc81c3) (w 0x2b2071c94f0fde 0x2f2072c6f3010e 0xa7c60940bd8496 0xd0c4bd853b14ae))) (q (q (w 0x3ae2ba899e81d3 0x1a1c5f384450ee5 0x197a076c18b0aca 0x191432986550a5e) (w 0x46c244817502e2 0x3be080867909ce 0x13c43ee84770de9 0xb6c2be8acc81e3)) (q (w 0x2f6446080f1066a 0x2c0418784d302ae 0x253c22b803f1196 0x116c2be8681102a) (w 0xfc46586390b02 0x24ec4a783eb0622 0x1a0440b8815127a 0x22ec26984570afa)))) (q (q (q (w 0x16bc2c340f190f6 0x3cc40b8c8a81e7 0x29ea079c5790572 0x3de045850f0162) (w 0x10d207cc5791435 0x1b344af8bb519d6 0x3ee348850b1552 0x28cc2dc818f0a39)) (q (w 0x279a07ec2e50b72 0x19e430d40ff810e 0x1a1a083c4210207 0xae42bc80d10ee6) (w 0x26ec43041098316 0x2674064805a821b 0x313202dc5c10266 0x16a064c18b12f2))) (q (q (w 0x7da02dc1370b0a 0xed2088c08d014e 0x172c31741158d4a 0x2bc2e282168237) (w 0x6c033800c823b 0xdec02280b28037 0x20437b80b70446 0x19245d2408180da)) (q (w 0x22f400088be8167 0x21ec2558040823f 0x77a020c861108e 0x295c22882db018a) (w 0x4864bd833d0046 0x2f8a091c4030925 0x2b4182812580f6 0x5e465041278dd6)))))) (q (q (q (q (q (w 0x21ec20788610253 0x2ca409388c1118e 0x4b645d85951196 0x18d456f829d0d65) (w 0xdb41ca80310a86 0x48c25e87a706ea 0x231c2078ced0396 0x205c49e897b1182)) (q (w 0x1f6c51b88150fde 0x1d82098c681103e 0x177c3598c6d05be 0x150c2a2863d0c6a) (w 0xdd41b683950062 0x48c25e87a7075a 0x4c42078ced0396 0x24f44bd88c1118e))) (q (q (w 0x28dc40a87ef102e 0xc6340881f0fb6 0x12098c0d10cc1 0x3bc43d40318062) (w 0x4ce43086c90632 0x4cc45d80311189 0x4b42ca80050262 0x133460988c28063)) (q (w 0x1419988cb01aa 0x232a096c6f3015a 0xc4043812d0206 0x207c40288c48207) (w 0x40e45d8103138a 0x142b6813110c1 0x22ec3798087015a 0x11c40818031118a)))) (q (q (q (w 0x28d42ec8b408063 0x96403d8083122a 0xc445e41038662 0xc401a88be8063) (w 0xa744a54031917a 0x25ec49e8a46806b 0x4ce2398030825b 0x23144638567023e)) (q (w 0x4e623888be826b 0xf41da401d803a 0x1bac1fd86670096 0x506494811e8097) (w 0x1bda0a1c0850661 0xc0a038c08500e2 0x2b437b80d50dba 0xb2c021814780e6))) (q (q (w 0xc40248133117e 0x22f409a86f3010e 0xdfc0514031800a 0x11602285530aae) (w 0x3102024c0ab023d 0x28e4168a4f1596 0x218443d81791385 0x103c0938b2901aa)) (q (w 0x231c45d8a4f1196 0x9640bc87d88267 0xccc430887b0bb2 0x2ca426680771976) (w 0x4cc20786eb024e 0x231c45d80ab1196 0x24ca093c8c10062 0x230c05180610536))))) (q (q (q (q (w 0x18645d88c7144a 0x1b4c36a81cf0205 0x28c09280ac8147 0x28e01885ff150a) (w 0xcc403d8a3508c9 0x2045e38062815b 0xc4045831d0646 0x29c54280ac80c7)) (q (w 0x28c33b85530aa2 0x184287808b00c6 0x22ec055813110c2 0x23040938031118e) (w 0x137425584ae80c7 0x199c02e85b1007a 0xf6375804d00ee 0x22fa031c47300c5))) (q (q (w 0x25fa051c0630596 0x2141b1884702f6 0x2b626180b70aae 0x5ec29c836b12e5) (w 0x40e261842f082a 0x211c0a180810639 0x2b40538a850206 0x2062178677029a)) (q (w 0x814542831f0019 0x20c0588379146a 0x2dc00b855700f6 0x3200bc50f0cee) (w 0x2b5c1088293038a 0x1ec0498a35040a 0x2a40538a850662 0x20418c887b002e)))) (q (q (q (w 0x5e28780730d92 0x60c3088071108d 0x2184096851b0faa 0x204c00b80d50dba) (w 0x231c08f80490aba 0x18c01888c1117e 0x9a00bc0a30d56 0x9e2f886f30556)) (q (w 0x40a380211059 0x153c01388cb117e 0x2342f886f300d6 0x740188017010e) (w 0x26c05380b6802f 0x20b408f4049811a 0x22f400b800480c7 0x25404e8256802f))) (q (q (w 0x1ae2ff80a7064e 0x22ec025841b1185 0x12e25b80251a62 0x230a038c36d04bd) (w 0x22ec02e80738192 0xae43448817126e 0x12c00b857f002e 0x15fc3448817126e)) (q (w 0x21ec23980170572 0x10c45f88c51652 0xdd43d3404b918e 0x72c0388123097a) (w 0x28dc49e88cb19da 0x205c4bd881f0fb6 0x5c15c857f0d12 0x176239804b1176))))))) (q (q (q (q (q (q (w 0x21ec11480ef10c1 0x12c36483191196 0x11cc02e80170572 0x1122025c8c50282) (w 0x12c463405d8196 0x1bb4238804b9182 0xa94115404b8096 0x13408488610956)) (q (w 0x1dc01e86eb1186 0x15fc34488170096 0xb2201ec0170572 0x9741c383a905be) (w 0x15452d803b03ba 0x1e9c400837502c6 0x56c25e81530eda 0x28dc41087570246))) (q (q (w 0x25ec0e5881d14da 0x1f6c6768817127a 0x103c0dc8689103e 0x13a01dc57f0572) (w 0x23c102800d0346 0x4041928175012a 0xec18c887b020a 0x18409081d5108e)) (q (w 0x205c29a86c91176 0x19dc460857f0d12 0x232c11488610096 0x11cc00b82b9007a) (w 0x33b423988ba801b 0x1f6c460800d096e 0xae42bf8689103e 0x1a54354400d802e)))) (q (q (q (w 0x34463403b85be 0x5c00c88bf08e2 0x3645e8005118e 0x624069801514e5) (w 0xed200ac685102e 0x12dc26e8025021a 0x3445f8b210ba6 0x232c00b82b90596)) (q (w 0x1a4c45f40199182 0x3430386c90596 0x5843dc8336807b 0x48c5c3404b97a2) (w 0x64c1de81850c12 0xa8c52b8b8b0d6e 0x207c3ed8817127a 0x2dcc0b78860809b))) (q (q (w 0x13e33c86c910f6 0xe3c02c817f09fd 0x125c304845080ab 0x1b2400c8b7280c3) (w 0x344658b21007a 0x294411285428033 0x112c22886370c76 0x75c0ee8bc5053e)) (q (w 0x5401d89b301f2 0x20843ab82b900ba 0x1fbc40b893d12f6 0x5c4628681102a) (w 0x19e4002800d0c1e 0xe3c03040778032 0x774026829f08a2 0xec4d980f903ae))))) (q (q (q (q (w 0x1744108757002a 0xae4344881712f6 0x1f6c27a88c516e6 0x12dc15c8689103e) (w 0x5c00686070d92 0x1a2440b893d0096 0x3437980170572 0x6403b88c1000a)) (q (w 0x2184255828a802b 0x41c46181090bda 0xf400680170ba6 0x26ec01288608097) (w 0x12dc26e83b50632 0xf415c86c90096 0x3446585d3002e 0x5401ec8c1004b))) (q (q (w 0x218413e893e8097 0x8a437985ed0642 0x1400680170572 0xc7441a811a80c3) (w 0x19e400684f50802 0xed436c86d7096e 0x1a2203bc4dd09c6 0x1dc3eb89cd01c2)) (q (w 0x12c460801700c2 0xc2405e4015802a 0x5445f404b83a2 0x9400c40158002) (w 0x64a012c001117e 0x205c0c2802505ca 0x1400b82b90d12 0x4e200ac0151182)))) (q (q (q (w 0x5a00ac0150002 0xfd408a40258226 0x183c5c88d2902c2 0x18645d88c30de6) (w 0x186030804b1185 0x15e42c1800d004a 0x9a00ac017002a 0x288c02640278b86)) (q (w 0x34303804f0de6 0x5c15c801504b2 0x20616f8b3c80ef 0x111c14f822503b5) (w 0x134431d844b1956 0x20843ab854119ca 0x25ec02e88150fde 0x8c415c8689102e))) (q (q (w 0x10243b6405d846e 0x5ec1a084ff1636 0x13402e875f0ed2 0x3430388c5009e) (w 0x25ec40f87db0262 0x24f4040801516a6 0x5c15c8689102e 0x6601e8018809b)) (q (w 0x231428580ed0c81 0x1dcc35682970572 0x62c40b8b070326 0x5c15c804d0d12) (w 0x22fc00c88c1000a 0x22fa012c0250002 0x1da00cc0010032 0x4c4344804b0a26)))))) (q (q (q (q (q (w 0x5c00c88bf0572 0xf600680250002 0x161401e80270511 0x3445f80250be2) (w 0x163c45d40278002 0x2c1c2d686f30c56 0x205c46180e90316 0x17c412c82b90d12)) (q (w 0x5c00a8019004a 0x23040028027001a 0x94030800c802b 0x5c00a85790b06) (w 0x11bc006c8bd003a 0x7e45c387ae802b 0x6620784fe802f 0x7650e8c65170d))) (q (q (w 0x231a012c0151199 0x43a013c8bb09b6 0x1e9c1ba802d13d6 0x25c034403d897a) (w 0x278401e888f008e 0x109405d80b900fa 0x100c42c806d0122 0x115c65084010822)) (q (w 0x14f440b897b002a 0x13e4340881f0fb6 0x23bc340881f0fb6 0x3fa01ec027002a) (w 0x7446580478dfa 0x181c609844b0c6e 0x1a0440b893d12f6 0x1f42f9404b898a)))) (q (q (q (w 0x3304087884113c2 0x45c24580a0809b 0x6c42089e101ae 0x314026806d00ce) (w 0xdd401680470096 0x205c4bd84f11736 0x207c3ed853d163e 0x100426284b70d02)) (q (w 0x9c2648ca10822 0x2dac19d402d807a 0x1f44f0810f027e 0x11c42b806d0be6) (w 0x13e201ec607010e 0x1a0440f87db005a 0x21ea016c8bb117a 0x3a400e404b8482))) (q (q (w 0x1a0440b893d0d22 0x232a00ec4bb098a 0x181c00e84c90096 0x1a0440f87db0a7a) (w 0xcea025c027004a 0x1bf405c86c315ce 0x13e2026c06d0122 0x1a0440f87db0096)) (q (w 0x1324120887e8097 0x205c49e8c6311da 0x219400a88ef0d02 0x1044026884a809f) (w 0x1f6c02784fd0802 0x24f463188ed103e 0x544778681102e 0xb4013804b10ca))))) (q (q (q (q (w 0x1324120887c8097 0x218c0988bc911ba 0xb402588cf11be 0x27aa013c015004e) (w 0x11b2016c0c50de2 0x45c1b180c30ca2 0x14400d8395087e 0x132443d8cc10202)) (q (w 0xf2025c4b709e6 0x10441f38087033e 0xb402584f50802 0x17a451b881712f6) (w 0x94340881f0fb6 0xb645e88bb004e 0xa9c287808b06ed 0x15d42ed82e3118a))) (q (q (w 0x2e6433388c70cfa 0xcf419f8a4f0482 0x304c465863f0c6e 0x21ec0988a2108a2) (w 0x1c8c45d886101aa 0x253c40b897b1042 0x1a0440e8a6d102a 0x13cc26484bb098a)) (q (w 0xf6013802d004a 0x21ec2078241118d 0x4c40bc84f51196 0x1f6c01e88bb10c2) (w 0x9c0168681103e 0x8c2964027917a 0x30bc2e280af0056 0x7c264887b0047)))) (q (q (q (w 0x4445428331061e 0x11c33d850f1196 0x20b40558613010e 0x7e01280270aba) (w 0x1b405c87db1861 0x5ec4958847107a 0x157443d80450992 0x143c055821f0cf6)) (q (w 0xc3c011882d0c26 0x232c0888a850662 0x21c023867b0a1e 0x157441680ab0c26) (w 0x7e00f8027004a 0x8e4658b6b00b5 0xe34036827b108d 0x60c3da84510dee))) (q (q (w 0x318c173851b105e 0x3542be80870046 0x20b4055861310c2 0x7c012855d1176) (w 0x111a00fc8bd004e 0xedc1b380571612 0xcf41ad8391072e 0x9e29585290052)) (q (w 0x2e0416184bb0ef1 0xdcc5088b090d32 0x7341cb833f068a 0x9c2848be10a82) (w 0x8d42fc8cdf0b5a 0x25ec03885db00be 0x20544a787ef102e 0x2074536881f146e))))))))) (q (q (q (q (q (q (q (w 0x103c28982b90d12 0x231c333801f118a 0x9433f801f0182 0x33b2013c8cb1176) (w 0x231c348840f09b2 0x1f6c40a894f0bd2 0x1a2440e8a6d103e 0xa615c803b040e)) (q (w 0x7c01280271176 0x230c5278be6804f 0x7c013802b918a 0x1f6c26484f4804f) (w 0x103c15c8689103e 0x5fc3a383ac805b 0x13fc01989d10077 0xf5c27285eb061e))) (q (q (w 0xb443d80410202 0x253c40b897b108e 0x207c3ed8a37102a 0x115c00f82b90d12) (w 0x9409580270a6a 0x29b420780d9081e 0x28dc4108757103a 0x7c15c8689103e)) (q (w 0xb401488ca805b 0x22ec4638025003e 0x230c0c5857a8053 0xae43448029102e) (w 0x3aa014c8bb003e 0x18dc218803305ba 0x60451085e90442 0x2184207897b01a2)))) (q (q (q (w 0x20843918015119a 0x28dc40a894f102e 0x2074536881f0fb6 0x115c00f82b90d12) (w 0x231c01480270a6a 0x4dc19d40159176 0x181c4658b6b060a 0x175431d80e2804f)) (q (w 0x1a442dd801d001e 0x2314015841b004e 0x205c49e893712f6 0x207c3ed8815129e) (w 0x3e15c86070d12 0x76303802300e5 0xc4c08080b30111 0x21ec46185ad096e))) (q (q (w 0x3a410385bb0242 0x19ec00e86ab09ee 0x24f449b84f1001e 0x1f6c40a894f102e) (w 0x7c15c8689103e 0x3e01280150c0e 0x22ea00ec18b0a75 0xb6c101400f801e)) (q (w 0x232c011c33d0306 0x4c422887730442 0x25ec43080d51186 0x205c00e8689102e) (w 0x5400782b90d12 0x8c46e401d803e 0x11443b9822111aa 0x218c14a81090262))))) (q (q (q (q (w 0x25ec00a800f003a 0x7c15c8689102e 0x28e403d82c0801f 0x6c403281dc802b) (w 0x540418a84803b 0x194c09740159472 0x281a011c6770392 0x185c30a84b50bba)) (q (w 0x2dc04581aa804f 0x2a1418080a7016a 0x24e2014c0850286 0x37c22a81450602) (w 0x43a015c1170876 0x15c4557401b8036 0x19344da8668805b 0x131436540339696))) (q (q (w 0x2ddc267403d8bc2 0xe9c3c68b5900f2 0x443d3876d004e 0x56456c4011872a) (w 0x9445f402782ae 0x3e00788bc804b 0x3f201fc03f1195 0x2941c840418a16)) (q (w 0x84c50540458816 0x24f404040478d22 0x160c15c8683102e 0x9c0bf404b800e) (w 0xd943a0845f00b2 0x13e452681fd058e 0x318c2608c830096 0x24ec40b893d036a)))) (q (q (q (w 0x1f6c51b8815129e 0x1c2c18681103e 0x6d4025875e804f 0x160c3408815129e) (w 0x744cf404d800e 0xae420c801700b2 0x5e00385830c3e 0x5c0c581a701f5)) (q (w 0x1d430f876d009a 0x1d5c00082b90782 0x205c49e88210e46 0x20544a787ef1276) (w 0x160c340881f146e 0x94200bc369000e 0x428380bf175a 0x1fbc49d8817127a))) (q (q (w 0x1a0440f8a37102a 0x1d843ca8369000e 0xb9c2618054803b 0x1141c8839509ea) (w 0x1d7c3a2801d0816 0x1f6c51b8817127a 0x1c2c18681103e 0x31ec016401d86d2)) (q (w 0x1062022c7ef0f7a 0x10406e804700b2 0xf0403a861f002e 0x1d5c00082b90d22) (w 0x205c49e88210e46 0x207c51b88151276 0xda400385830d02 0x1a142908816802f)))))) (q (q (q (q (q (w 0xf8437a4041800e 0x11e00386ff08ae 0xb12026c0e51199 0x28d433b88c70156) (w 0x20c03d8707074a 0xcc419a814304b2 0x13c4003867f0632 0x6cc45d404f808e)) (q (w 0x13c3ed80470986 0x22ec4638bdf103e 0x13e0038003009a 0x26d40b5802b0035) (w 0x1ac04f80230c8e 0x95c33b80e7025e 0x17fc04180a70642 0xa4004810e8037))) (q (q (w 0x130c633884700da 0x207c3ed801b10f6 0xc8445d88c717be 0x39c003804708ae) (w 0x1340278a85119a 0x21ec41681288013 0xf745bd80210802 0x115c0468087119a)) (q (w 0xd5a00dc007008e 0xfbc51280db01ee 0x1b4042887b0026 0x205c4238179127a) (w 0x103c5ef85491942 0x13c445d88c70156 0x218400d8047000e 0xe1404c40098012)))) (q (q (q (w 0x1c00188cb0012 0x3342004c007004a 0x43c07a845f0716 0x21ec633884700da) (w 0x27cc3ed811d12ba 0x2b6441d883d105a 0x1c198830f1256 0x21c02380090982)) (q (w 0x18c200dc0e71176 0xfe41f682570656 0x17d4053842d18a6 0x218400d8a850092) (w 0x6e043808d08ae 0x2184463801501e1 0x19fc00d8707000e 0x1c00186c909e2))) (q (q (w 0x36a00ac0470012 0x1b405b810f0152 0x211c07b808712a6 0x157441680ab10f6) (w 0x2a841738227159a 0x242608007002a 0xc4658479008e 0xe23788bf000e)) (q (w 0x2332004c0350d65 0x560038003001a 0x22ec66985130b75 0x24f44a787db00c6) (w 0x1a1440b8815103e 0x11c00a84c1000e 0x22f200dc0031196 0x24f400440238006))))) (q (q (q (q (w 0xe2c45d400992f6 0x6c00487d519a2 0x5402988cb0d22 0x8c0008535008e) (w 0x60118043000e 0x24ec4a5820f1259 0x54440b881512f6 0x6e26080070d0a)) (q (w 0x33e401c860b0795 0x24b46688c830c72 0x243df87d51072 0x130446586910036) (w 0x14c2178007023e 0xe14004c34b117a 0xc29a80470002 0x7a000c8bf002a))) (q (q (w 0x11c001800108e6 0x30f443d4001800e 0x21c0728b7b10c2 0x150c5ab81b68007) (w 0x2d4c31a845d09a2 0xef467087af0c2e 0x103c22c8a610022 0xda400188c7094a)) (q (w 0x24f449b8001118a 0x20543f7893b102e 0x29b440f87db146e 0xf840038681103a) (w 0x430988cd1176 0x1c01f80070886 0x230426188f28007 0x11e40014011800e)))) (q (q (q (w 0xf043b34003917e 0x187c0ae893b0e9a 0x6441b488150bca 0x231430988bb0d02) (w 0x11c00080070982 0x11e4003803f0006 0xc44664003917e 0x5600380010006)) (q (w 0x1a12000c0011189 0x2054359894b053a 0x10bc10588290f62 0x130400088bd023e) (w 0x543488003000e 0xfc00180070dea 0x11cc000c8bf000e 0xc237801e8007))) (q (q (w 0x437d80070002 0x11cc00780068003 0x9e4238846f1182 0xe003800108e6) (w 0x165a007c007007e 0x319401340158e1e 0x205c49e8001002e 0x1a0c46080990d22)) (q (w 0x22fc00380010572 0x5e23b800f0006 0x12c31f82a10039 0x3334492802d047a) (w 0x1fbc49d88210e46 0x415c8683102a 0x1c46088bf001e 0xc01088c50132))))))) (q (q (q (q (q (w 0x230c23c8017119a 0x18f4150401b918e 0x12c2ec801d0a7e 0xc6402286e10362) (w 0x231400d84b70986 0x230c04c84790042 0x20543f788210e46 0x3c00082b90d06)) (q (w 0x5c46686f3117e 0xc00388c1118e 0xdc03f85f28037 0x5ec4238b7d00de) (w 0x130c27a8bc90802 0x1b74073803310f6 0x1f6c45d804105b6 0x415c8683103e))) (q (q (w 0x231c45f800f0d56 0x1c4608017119a 0x2a00ec01b0006 0x231c00b88cd0de6) (w 0x130c633801116fa 0xae4341881f0fb6 0x1c46088bf0002 0xca005c01d0006)) (q (w 0x148416d86dd01ce 0x205c00d800b10f6 0x1c00082b90d06 0x2334463800f0d56) (w 0x6ba005c477002e 0xae4341881f0fb6 0x130c003800b0002 0x4600188bf1182)))) (q (q (q (w 0xf41dd803b0031 0x253c3488c630982 0x129440b893d102a 0xae4341881f0fb6) (w 0xba00bc0070002 0x2b2c2d98015074e 0x1b7c00980c7019a 0x205c49e88610dba)) (q (w 0x12fc3ed84a50d56 0x2c04c881f02ca 0xae43418443001e 0x22fc46080070002) (w 0x46419840138006 0x39c25383b5012e 0x42c0fd40158376 0x5cc0ba813d0276))) (q (q (w 0x4c00a8a85012a 0x233418c8165096e 0x19b40678847002e 0x20843ab88c30132) (w 0x2074536881f146e 0x415c867f0d06 0x230400588bf001e 0x4443d8003000e)) (q (w 0x4007800b01e6 0x1c08f8477000e 0x160c04c400b8006 0x3e00080070016) (w 0x22008c003117d 0x4005856f0b06 0x440018007001e 0x1c007800d119a))))) (w 0x1c00780030dea 0xa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h32 h44 h46 h58 h59 h64 h80 h91 h92 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3924 u12 12) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2570541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),Z2011,Z2852⟩,⟨⟨Z288,Z3971,Z288,Z288⟩,(R u96 Z1226 96),(R u108 (R u76 Z2269 76) 108),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z545 76),Z4138,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 Z1540 96),(R u108 Z2467 108),(R u96 Z3308 96)⟩,⟨(R (R Z803 u12 12) u32 32),(R Z1813 u97 97),Z2666,Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),Z2047,Z2900⟩,⟨⟨(R Z349 u69 69),Z4031,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1310 u58 58),Z2369,(R u121 Z3137 121)⟩,⟨⟨Z657,Z4166,Z657,Z657⟩,(R u96 Z1588 96),(R Z2567 u58 58),Z3337⟩,⟨Z927,(R u108 Z1862 108),Z2691,Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,(R Z2112 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z443 65),(R (R Z4056 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1456 21),Z2388,Z3207⟩,⟨Z715,Z1724,(R Z2616 u59 59),Z3470⟩,⟨Z981,(R u101 Z1932 101),Z2790,Z3719⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z3945 u27 27) u91 91),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1194,(R u108 Z2197 108),(R u121 Z2973 121)⟩,⟨⟨Z495,Z4114,Z495,Z495⟩,Z1510,Z2424,Z3261⟩,⟨Z741,(R Z1763 u97 97),Z2649,Z3525⟩,⟨Z1016,(R u37 Z1970 37),Z2814,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z2020,Z2862⟩,⟨⟨Z308,Z3977,Z308,Z308⟩,(R u57 Z1242 57),(R u37 Z2296 37),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4144,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1544,Z2488,Z3317⟩,⟨Z897,Z1822,Z2676,Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),Z2058,Z2906⟩,⟨⟨Z374,Z4039,Z374,Z374⟩,(R Z1314 u58 58),Z2374,(R Z3155 u117 117)⟩,⟨(R Z670 u69 69),(R Z1605 u91 91),Z2588,Z3375⟩,⟨(R Z932 u81 81),(R u37 Z1875 37),Z2698,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R (R Z2139 u44 44) u46 46),(R u121 Z2933 121)⟩,⟨⟨Z466,(R (R Z4062 u27 27) u91 91),Z466,Z466⟩,Z1470,Z2392,Z3211⟩,⟨(R Z721 u80 80),Z1732,Z2630,Z3491⟩,⟨Z990,(R u101 Z1936 101),Z2794,Z3735⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3952,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u96 Z1213 96),(R u108 Z2203 108),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z499 76),Z4120,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1520,Z2428,Z3292⟩,⟨Z766,Z1773,Z2653,Z3545⟩,⟨Z1031,(R u37 Z1974 37),(R Z2827 u53 53),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),Z2029,(R Z2880 u64 64)⟩,⟨⟨Z332,Z4017,Z332,Z332⟩,(R u121 Z1271 121),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨Z621,Z4150,Z621,Z621⟩,Z1569,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3322⟩,⟨(R Z904 u17 17),(R Z1839 u44 44),Z2680,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R u57 Z2070 57),Z2910⟩,⟨⟨Z379,Z4043,Z379,Z379⟩,(R Z1336 u92 92),Z2378,(R (R Z3180 u58 58) u64 64)⟩,⟨Z683,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2592,Z3415⟩,⟨Z943,(R u101 Z1891 101),Z2766,Z3707⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,(R u85 Z1169 85),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z2938 121)⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,(R u85 Z1487 85),Z2400,(R (R Z3236 u59 59) u64 64)⟩,⟨Z727,Z1750,Z2641,Z3505⟩,⟨Z1001,(R u101 Z1940 101),(R Z2801 u117 117),Z3757⟩⟩,⟨⟨⟨Z186,Z3958,Z186,Z186⟩,(R u96 Z1217 96),(R u108 (R u76 Z2256 76) 108),(R u121 Z2982 121)⟩,⟨⟨Z504,Z4125,Z504,Z504⟩,(R u96 Z1529 96),Z2435,Z3298⟩,⟨(R Z773 u80 80),Z1785,Z2657,Z3564⟩,⟨(R Z1039 u92 92),(R u101 Z1987 101),Z2837,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),Z2035,Z2886⟩,⟨⟨Z336,Z4025,Z336,Z336⟩,Z1296,Z2358,(R u57 Z3118 57)⟩,⟨⟨Z647,Z4162,Z647,Z647⟩,(R (R Z1578 u27 27) u32 32),Z2560,Z3328⟩,⟨Z923,Z1845,Z2685,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨(R Z404 u80 80),Z4049,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1409,Z2383,Z3193⟩,⟨(R Z697 u46 46),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2606,Z3427⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1906 37),Z2771,Z3713⟩⟩,⟨⟨⟨Z160,Z3917,Z160,Z160⟩,Z1182,(R (R Z2191 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z488 76),Z4110,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1496,Z2411,Z3257⟩,⟨Z731,Z1758,Z2645,Z3517⟩,⟨Z1012,(R u37 Z1959 37),Z2806,Z3761⟩⟩,⟨⟨⟨Z262,Z3964,Z262,Z262⟩,Z1221,(R u108 (R u76 Z2264 76) 108),(R u121 Z3037 121)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4132,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,Z1536,(R (R (R Z2458 u44 44) u46 46) u64 64),(R u96 Z3303 96)⟩,⟨Z781,Z1801,Z2662,Z3589⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),Z2841,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z2016,(R Z2855 u117 117)⟩,⟨⟨(R Z294 u69 69),Z3972,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1227,(R u108 Z2270 108),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z547 76),Z4139,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1541 96),(R u108 Z2472 108),(R u96 Z3309 96)⟩,⟨Z883,(R Z1814 u97 97),Z2667,Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),Z2051,Z2902⟩,⟨⟨(R Z352 u69 69),Z4033,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1311 u58 58),Z2371,(R u121 Z3138 121)⟩,⟨⟨(R Z666 u69 69),Z4167,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1589 96),Z2574,Z3339⟩,⟨Z928,(R u108 Z1864 108),Z2692,Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),Z2117,(R u121 Z2930 121)⟩,⟨⟨Z455,(R (R Z4057 u27 27) u91 91),Z455,Z455⟩,(R u21 Z1461 21),Z2389,Z3208⟩,⟨(R Z718 u80 80),Z1726,(R Z2618 u59 59),Z3471⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1933 101),Z2791,Z3721⟩⟩,⟨⟨⟨Z177,Z3949,Z177,Z177⟩,Z1195,(R u108 Z2198 108),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z496 76),Z4115,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1517,Z2425,Z3262⟩,⟨Z745,Z1765,Z2650,Z3534⟩,⟨Z1018,(R u37 Z1971 37),Z2815,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),Z2022,Z2865⟩,⟨⟨Z317,Z3978,Z317,Z317⟩,(R u57 Z1245 57),(R Z2299 u46 46),(R u108 Z3095 108)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4145,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1545,(R u57 Z2490 57),Z3318⟩,⟨Z898,Z1824,Z2677,Z3613⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,(R u85 Z1112 85),Z2062,Z2907⟩,⟨⟨Z375,Z4040,Z375,Z375⟩,Z1319,Z2375,Z3158⟩,⟨Z671,(R u96 Z1636 96),Z2589,Z3385⟩,⟨(R Z934 u81 81),(R u37 Z1879 37),Z2699,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u121 Z2934 121)⟩,⟨⟨Z469,(R (R Z4063 u27 27) u91 91),Z469,Z469⟩,(R u85 Z1475 85),Z2394,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z723 u80 80),(R Z1734 u33 33),Z2632,Z3495⟩,⟨Z992,(R u101 Z1937 101),Z2795,Z3737⟩⟩,⟨⟨⟨Z183,Z3953,Z183,Z183⟩,Z1214,(R u108 Z2204 108),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z500 76),Z4121,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1521 u32 32),Z2429,(R u96 Z3294 96)⟩,⟨Z768,Z1774,Z2654,Z3547⟩,⟨(R Z1036 u92 92),Z1983,(R Z2829 u53 53),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),Z2030,(R Z2881 u64 64)⟩,⟨⟨Z333,(R (R Z4018 u27 27) u91 91),Z333,Z333⟩,(R u121 Z1280 121),(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,Z1573,Z2541,Z3323⟩,⟨(R Z908 u17 17),(R Z1842 u44 44),Z2682,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R u57 Z2074 57),Z2911⟩,⟨⟨(R Z400 u80 80),Z4046,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1337 u92 92),Z2379,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨Z688,(R u96 (R Z1654 u92 92) 96),Z2593,Z3418⟩,⟨Z946,(R u101 Z1895 101),Z2767,Z3708⟩⟩,⟨⟨⟨Z148,Z3914,Z148,Z148⟩,(R u85 Z1170 85),(R u108 Z2154 108),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4105,Z479,Z479⟩,(R u85 Z1488 85),Z2401,Z3245⟩,⟨Z728,Z1754,Z2642,Z3506⟩,⟨Z1003,(R u101 Z1941 101),(R Z2802 u117 117),Z3758⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3959,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1218,(R u108 (R u76 Z2258 76) 108),(R u121 Z3026 121)⟩,⟨⟨Z505,Z4129,Z505,Z505⟩,(R u96 Z1530 96),Z2444,(R u96 Z3299 96)⟩,⟨(R Z774 u80 80),(R Z1788 u33 33),Z2658,Z3566⟩,⟨(R Z1040 u92 92),(R u101 Z1988 101),Z2838,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),Z2043,Z2889⟩,⟨⟨Z343,Z4026,Z343,Z343⟩,Z1299,Z2361,(R u57 Z3124 57)⟩,⟨⟨Z648,Z4163,Z648,Z648⟩,(R u96 Z1582 96),(R Z2562 u58 58),Z3331⟩,⟨Z924,(R u108 Z1853 108),Z2686,Z3653⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1141 21),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R Z405 u80 80),(R (R Z4053 u27 27) u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1449 21),Z2385,Z3198⟩,⟨Z705,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2610,Z3445⟩,⟨Z968,(R u37 Z1908 37),(R Z2776 u53 53),Z3715⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3940,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1188,(R (R Z2193 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z489 76),Z4111,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1500,Z2416,Z3258⟩,⟨Z734,(R Z1760 u97 97),Z2646,Z3519⟩,⟨Z1013,(R u37 Z1960 37),Z2811,Z3762⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z3965 u27 27) u91 91),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1222 96),(R u108 (R u76 Z2265 76) 108),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z539 76),Z4133,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 Z1537 96),(R (R Z2459 u46 46) u64 64),Z3304⟩,⟨Z786,Z1808,Z2663,Z3591⟩,⟨(R u21 Z1050 21),(R u101 Z1998 101),Z2842,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3826,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2017,(R Z2856 u117 117)⟩,⟨⟨(R Z296 u69 69),Z3973,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1228 96),Z2276,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z551,Z4140,Z551,Z551⟩,(R u96 Z1542 96),(R u108 Z2473 108),(R u96 Z3310 96)⟩,⟨Z894,Z1818,Z2674,Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),Z2053,Z2903⟩,⟨⟨Z359,(R (R Z4034 u27 27) u91 91),Z359,Z359⟩,(R Z1312 u58 58),Z2372,(R u121 Z3143 121)⟩,⟨(R Z668 u69 69),Z1595,Z2580,Z3341⟩,⟨Z929,Z1867,Z2694,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2126,(R u121 Z2931 121)⟩,⟨⟨Z459,(R (R Z4058 u27 27) u91 91),Z459,Z459⟩,(R u21 Z1462 21),Z2390,Z3209⟩,⟨(R Z719 u80 80),Z1727,(R Z2619 u59 59),Z3473⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1934 101),Z2792,Z3722⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3950,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1201,(R u108 Z2201 108),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z497 76),Z4116,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1518,Z2426,Z3263⟩,⟨Z748,Z1770,Z2651,Z3539⟩,⟨Z1027,(R u37 Z1972 37),Z2823,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3830,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1080 21),Z2025,Z2872⟩,⟨⟨(R Z323 u5 5),Z3979,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1256 u17 17) u27 27),(R u101 Z2304 101),(R Z3100 u92 92)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4146,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1546,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3319⟩,⟨Z899,Z1830,Z2678,Z3620⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,Z1128,Z2063,Z2908⟩,⟨⟨Z376,Z4041,Z376,Z376⟩,Z1331,Z2376,Z3167⟩,⟨Z674,(R u96 Z1641 96),Z2590,Z3399⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2753,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R (R Z2141 u44 44) u58 58),(R u121 Z2935 121)⟩,⟨⟨Z476,(R (R Z4064 u27 27) u91 91),Z476,Z476⟩,(R u85 Z1481 85),Z2395,(R (R Z3233 u59 59) u64 64)⟩,⟨Z724,(R Z1735 u33 33),Z2636,Z3500⟩,⟨Z995,(R u101 Z1938 101),Z2796,Z3752⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3954,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1215,Z2222,(R u121 Z2980 121)⟩,⟨⟨(R u76 Z501 76),Z4122,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1524 u32 32),Z2430,Z3295⟩,⟨(R Z771 u80 80),Z1775,Z2655,Z3560⟩,⟨(R Z1037 u92 92),(R u101 Z1985 101),(R Z2830 u53 53),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),Z2031,(R Z2884 u64 64)⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,Z1288,(R u101 Z2322 101),(R u57 Z3112 57)⟩,⟨⟨(R Z643 u5 5),Z4152,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1575 u27 27) u32 32),Z2547,Z3325⟩,⟨Z920,(R Z1843 u44 44),Z2683,Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1132 21),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R Z401 u80 80),Z4047,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1338 u92 92),Z2381,(R (R Z3183 u46 46) u58 58)⟩,⟨(R Z694 u46 46),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2594,Z3420⟩,⟨Z955,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2768,Z3710⟩⟩,⟨⟨⟨Z151,Z3915,Z151,Z151⟩,(R u85 Z1171 85),Z2168,(R u121 Z2940 121)⟩,⟨⟨(R Z480 u12 12),Z4106,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u85 Z1490 85),Z2406,Z3246⟩,⟨Z729,Z1755,Z2643,Z3512⟩,⟨Z1007,Z1957,(R Z2803 u117 117),Z3759⟩⟩,⟨⟨⟨Z190,Z3960,Z190,Z190⟩,(R u96 Z1219 96),(R u108 (R u76 Z2259 76) 108),(R u121 Z3027 121)⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,Z1532,(R (R (R Z2456 u44 44) u46 46) u64 64),(R u96 Z3300 96)⟩,⟨(R Z775 u80 80),(R Z1791 u33 33),Z2659,Z3569⟩,⟨(R Z1041 u92 92),(R u101 Z1995 101),Z2839,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),Z2044,Z2894⟩,⟨⟨Z344,Z4027,Z344,Z344⟩,Z1300,Z2362,(R Z3129 u53 53)⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,(R u96 Z1583 96),(R Z2563 u58 58),Z3333⟩,⟨Z925,(R u108 Z1858 108),Z2688,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),(R (R Z4054 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1452 21),Z2386,Z3205⟩,⟨Z707,Z1712,Z2613,Z3458⟩,⟨Z969,(R u37 Z1911 37),(R Z2777 u53 53),Z3716⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3943,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1189,(R (R Z2194 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,Z1506,Z2420,Z3259⟩,⟨Z735,(R Z1761 u97 97),Z2647,Z3521⟩,⟨Z1014,(R u37 Z1961 37),Z2812,Z3763⟩⟩,⟨⟨⟨Z284,Z3969,Z284,Z284⟩,(R u96 Z1223 96),(R u108 (R u76 Z2267 76) 108),(R Z3050 u91 91)⟩,⟨⟨(R u76 Z542 76),Z4134,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1538 96),(R (R Z2460 u44 44) u64 64),(R u96 Z3305 96)⟩,⟨Z792,Z1809,Z2664,Z3598⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1999 101),Z2849,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2019,Z2859⟩,⟨⟨(R Z298 u69 69),Z3974,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1231,(R u37 Z2290 37),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z564 u91 91),Z4141,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1543,(R Z2485 u80 80),Z3311⟩,⟨Z896,Z1819,Z2675,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3872,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),Z2054,Z2905⟩,⟨⟨Z370,Z4038,Z370,Z370⟩,(R Z1313 u58 58),Z2373,(R u121 Z3144 121)⟩,⟨(R Z669 u69 69),Z1599,Z2586,Z3351⟩,⟨(R Z930 u81 81),(R u37 Z1873 37),Z2696,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3902 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z2932 121)⟩,⟨⟨Z465,(R (R Z4061 u27 27) u91 91),Z465,Z465⟩,(R u21 Z1467 21),Z2391,Z3210⟩,⟨(R Z720 u80 80),Z1729,Z2621,Z3475⟩,⟨Z989,(R u101 Z1935 101),Z2793,Z3733⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3951,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1206 u32 32),(R u108 Z2202 108),(R u121 Z2977 121)⟩,⟨⟨(R u76 Z498 76),Z4117,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1519,Z2427,Z3291⟩,⟨Z763,Z1771,Z2652,Z3543⟩,⟨Z1028,(R u37 Z1973 37),Z2824,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),Z2028,Z2875⟩,⟨⟨Z331,Z3980,Z331,Z331⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3105⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4147,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1553,(R u121 Z2516 121),Z3321⟩,⟨Z901,Z1831,Z2679,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u57 Z2067 57),Z2909⟩,⟨⟨Z377,Z4042,Z377,Z377⟩,(R Z1335 u92 92),Z2377,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨Z677,(R u96 Z1647 96),Z2591,Z3412⟩,⟨Z942,(R u101 Z1889 101),Z2764,Z3689⟩⟩,⟨⟨⟨Z139,Z3910,Z139,Z139⟩,(R u85 Z1168 85),(R (R Z2142 u46 46) u58 58),(R u121 Z2936 121)⟩,⟨⟨Z477,Z4103,Z477,Z477⟩,(R u85 Z1482 85),Z2399,(R (R Z3234 u59 59) u64 64)⟩,⟨Z725,(R Z1737 u33 33),Z2639,Z3501⟩,⟨Z1000,(R u101 Z1939 101),Z2797,Z3756⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3957,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u96 Z1216 96),(R u108 (R u76 Z2253 76) 108),(R u121 Z2981 121)⟩,⟨⟨Z502,Z4123,Z502,Z502⟩,(R u96 Z1527 96),Z2432,(R u96 Z3297 96)⟩,⟨(R Z772 u80 80),Z1782,Z2656,Z3561⟩,⟨Z1038,(R u101 Z1986 101),(R Z2832 u53 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1102,Z2034,(R Z2885 u64 64)⟩,⟨⟨Z335,Z4024,Z335,Z335⟩,Z1294,Z2325,(R u57 Z3117 57)⟩,⟨⟨Z645,Z4153,Z645,Z645⟩,(R (R Z1576 u27 27) u32 32),Z2551,Z3327⟩,⟨Z922,(R Z1844 u44 44),Z2684,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨(R Z403 u80 80),Z4048,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1340 u92 92),Z2382,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R Z695 u46 46),(R u96 (R Z1656 u80 80) 96),Z2600,Z3424⟩,⟨(R (R Z957 u17 17) u27 27),Z1905,Z2770,Z3712⟩⟩,⟨⟨⟨Z157,Z3916,Z157,Z157⟩,Z1180,Z2170,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z486 76),Z4107,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u85 Z1493 85),Z2408,Z3247⟩,⟨Z730,Z1756,Z2644,Z3515⟩,⟨Z1011,Z1958,(R Z2804 u117 117),Z3760⟩⟩,⟨⟨⟨Z261,Z3963,Z261,Z261⟩,Z1220,(R u108 (R u76 Z2262 76) 108),(R u121 Z3036 121)⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,Z1533,(R (R Z2457 u44 44) u46 46),Z3301⟩,⟨Z779,Z1797,Z2661,Z3570⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),Z2840,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),Z2045,Z2898⟩,⟨⟨Z346,Z4030,Z346,Z346⟩,Z1305,Z2365,(R u121 Z3132 121)⟩,⟨⟨Z656,Z4165,Z656,Z656⟩,(R u96 Z1587 96),(R Z2565 u58 58),Z3335⟩,⟨Z926,(R u108 Z1859 108),Z2689,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z414 1),(R (R Z4055 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1455 21),Z2387,Z3206⟩,⟨Z714,Z1723,(R Z2615 u59 59),Z3467⟩,⟨Z972,(R u37 Z1912 37),(R Z2778 u53 53),Z3718⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3944,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1192,(R (R Z2195 u44 44) u59 59),(R u121 Z2945 121)⟩,⟨⟨Z492,Z4113,Z492,Z492⟩,Z1507,Z2421,Z3260⟩,⟨Z736,(R Z1762 u97 97),Z2648,Z3524⟩,⟨Z1015,(R u37 Z1969 37),Z2813,Z3765⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,(R u96 Z1225 96),(R u108 (R u76 Z2268 76) 108),Z3052⟩,⟨⟨(R u76 Z543 76),Z4137,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1539 96),(R (R (R Z2461 u44 44) u46 46) u64 64),(R u96 Z3306 96)⟩,⟨(R (R Z798 u12 12) u32 32),Z1811,Z2665,Z3601⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),Z2850,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
