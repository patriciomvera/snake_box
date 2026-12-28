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
private def s2570541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 57349) (lf 57349)) (node (lf 89464347826474012186542088) (lf 138555109113976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 181425459019852) (lf 62129454227529)) (node (node (lf 13490266249) (lf 3293515) (lf 13490266249) (lf 13490266249)) (lf 26941189333009) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 12147990677) (lf 3506553) (lf 12147990677) (lf 12147990677)) (lf 9224227824150620029082) (lf 123709890978005) (lf 2056371)) (node (node (lf 87421577519247) (lf 126455112319016) (lf 87421577519247) (lf 87421577519247)) (lf 125908377215173) (lf 53332689952801) (lf 1720444884832075838))) (node (node (node (lf 11074084997) (lf 3408169) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 13758931085) (lf 136904835915977)) (node (node (lf 25840603750407) (lf 3359067) (lf 25840603750407) (lf 25840603750407)) (lf 16174686381) (lf 6107603027) (lf 1144046262788341966)) (node (node (lf 10671546503) (lf 3506559) (lf 10671546503) (lf 10671546503)) (lf 12685058221) (lf 9298167940976811344076) (lf 16712130791)) (node (node (lf 29140078370853) (lf 1753174) (lf 29140078370853) (lf 29140078370853)) (lf 56629748359175) (lf 194620404039779) (lf 141304359002337))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 82209907429036952849072140) (lf 3309923) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 33538930286629) (lf 186922681532436) (lf 132507192107217)) (node (node (lf 87421711769747) (lf 92369446043676) (lf 87421711769747) (lf 87421711769747)) (lf 12819325087) (lf 69825364451415) (lf 140754200461544)) (node (node (lf 125906229436549) (lf 117661971955796) (lf 125906229436549) (lf 125906229436549)) (lf 1035941177416278150) (lf 9003074085041039229092) (lf 17249018081))) (node (node (node (lf 40134925950981) (lf 3178821) (lf 40134925950981) (lf 40134925950981)) (lf 3154436111) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 1007667)) (node (node (lf 103914386137229) (lf 109961766567966) (lf 103914386137229) (lf 103914386137229)) (lf 17181425840) (lf 123710025097375) (lf 1711436586065690684)) (node (node (lf 95668787273862) (lf 131956428636256) (lf 95668787273862) (lf 95668787273862)) (lf 128106595147973) (lf 8781695141208057757862) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3293473) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 14631420108) (lf 57731139051561)) (node (node (lf 42333143965709) (lf 3293521) (lf 42333143965709) (lf 42333143965709)) (lf 62125695672361) (lf 132505178579089) (lf 13503521126143398363182)) (node (node (lf 14295670933) (lf 3342715) (lf 14295670933) (lf 14295670933)) (lf 68723570860061) (lf 121510733455517) (lf 9224480056518695862450)) (node (node (lf 122606218043535) (lf 139649252048936) (lf 122606218043535) (lf 122606218043535)) (lf 117111747289221) (lf 1585320401457250336) (lf 141304358887647))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 8707854109071898083468) (lf 132506789388489)) (node (node (lf 113809185431687) (lf 3277151) (lf 113809185431687) (lf 113809185431687)) (lf 16174686353) (lf 14430150867) (lf 1144045712428351662)) (node (node (lf 118208171532423) (lf 92368640737296) (lf 118208171532423) (lf 118208171532423)) (lf 16980091053) (lf 9298154428528259072156) (lf 16577781975)) (node (node (lf 55528088969221) (lf 1966192) (lf 55528088969221) (lf 55528088969221)) (lf 12027736546106405347334) (lf 55531981545509) (lf 17249067257))) (node (node (node (lf 11208302727) (lf 3522869) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 14966972615) (lf 68727060930661)) (node (node (lf 936845489248256136) (lf 3424613) (lf 936845489248256136) (lf 936845489248256136)) (lf 11363464596172608782356) (lf 990909030104334484) (lf 132507057856689)) (node (node (lf 837756402579759250) (lf 116558702215196) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325151) (lf 52232641437727) (lf 8389615675)) (node (node (lf 1026919682631049348) (lf 131955623329876) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 40136939708425) (lf 9003074085041038983332) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 3211591) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 53331750363153) (lf 132507057627309)) (node (node (lf 29139004465157) (lf 3408241) (lf 29139004465157) (lf 29139004465157)) (lf 4228358203) (lf 1108007568553853078) (lf 1666398938913718322)) (node (node (lf 990878240020267148) (lf 125354929586206) (lf 990878240020267148) (lf 990878240020267148)) (lf 55530505183301) (lf 140202699612319) (lf 139105067180221)) (node (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (lf 128107132035269) (lf 1908841) (lf 3178765)))) (node (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 7315497029) (lf 66527500509225)) (node (node (lf 112709673787525) (lf 3473749) (lf 112709673787525) (lf 112709673787525)) (lf 97318524493969) (lf 132506252353681) (lf 132507192058063)) (node (node (lf 117110136283269) (lf 3441021) (lf 117110136283269) (lf 117110136283269)) (lf 68723570745373) (lf 123709890928797) (lf 16712114357)) (node (node (lf 999903581552459918) (lf 125356405981236) (lf 999903581552459918) (lf 999903581552459918)) (lf 1026937276696404100) (lf 1153045214564942032) (lf 9445881521099734106334))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 7449747535) (lf 128108474212521)) (node (node (lf 96217938911367) (lf 3408225) (lf 96217938911367) (lf 96217938911367)) (lf 1378133375302656018) (lf 14430134419) (lf 62129722695729)) (node (node (lf 10067542152) (lf 116557896908816) (lf 10067542152) (lf 10067542152)) (lf 139100905906333) (lf 69825498701915) (lf 25233924152)) (node (node (lf 99517413531813) (lf 116561655005256) (lf 99517413531813) (lf 99517413531813)) (lf 113812943986823) (lf 13134568226422340206628) (lf 141304224751857))) (node (node (node (lf 13355835527) (lf 3277117) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 14966972559) (lf 68727060930605)) (node (node (lf 3422724115) (lf 3359079) (lf 3422724115) (lf 3422724115)) (lf 103915996995749) (lf 1098999269653250196) (lf 9445818464107210014928)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (lf 12819341489) (lf 105785658223678075989245982) (lf 17114833147)) (node (node (lf 56627600613383) (lf 125358687682646) (lf 56627600613383) (lf 56627600613383)) (lf 44535120437257) (lf 56631493189671) (lf 3260675))) (node (node (node (lf 9731907717) (lf 3375433) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 101553901350691461298487312) (lf 1080994217999302828)) (node (node (lf 10182836931262867980292) (lf 3359091) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8254906427) (lf 12765696389844703002650) (lf 2007251)) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (lf 55531042086981) (lf 140202699514015) (lf 9445872513900345131228)) (node (node (lf 31339370061863) (lf 139653278580836) (lf 31339370061863) (lf 31339370061863)) (lf 936859236700815496) (lf 57731273498665) (lf 3227925)))) (node (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 15906513101) (lf 128108608659625)) (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (lf 11879686313) (lf 8855446076609906933904) (lf 132507191861423)) (node (node (lf 47830836371463) (lf 3383707) (lf 47830836371463) (lf 47830836371463)) (lf 12685107357) (lf 139103053717709) (lf 16443547861)) (node (node (lf 53328528793617) (lf 138550545711156) (lf 53328528793617) (lf 53328528793617)) (lf 56630151028807) (lf 140752589668560) (lf 9445881518900173848766))) (node (node (node (lf 4764803079) (lf 3277107) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 7449862223) (lf 136904835670185)) (node (node (lf 927837190414786694) (lf 3514795) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 1531270608053633044) (lf 111225344864161882050265136)) (node (node (lf 1212552) (lf 136349106503696) (lf 1212552) (lf 1212552)) (lf 69823216607263) (lf 53332690001951) (lf 1153058410315284712)) (node (node (lf 125905424130181) (lf 131954818023496) (lf 125905424130181) (lf 125905424130181)) (lf 127008023109831) (lf 130307766132901) (lf 17249050865))) (node (node (node (lf 7305658333200028598407) (lf 3277119) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 53331750412361) (lf 13429734148748914294828)) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 1540278906820018198) (lf 9445818464106941382832)) (node (node (lf 10478020867438799962132) (lf 139648446742556) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12752224432) (lf 123710025162959) (lf 17114816699)) (node (node (lf 96218610196615) (lf 138552827412566) (lf 96218610196615) (lf 96218610196615)) (lf 12101532526851584983048) (lf 13208364209916567142438) (lf 3391749))) (node (node (node (lf 110512261111941) (lf 3490121) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 132506252353743) (lf 69826572574823)) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (lf 12819325083) (lf 14967070875) (lf 2023635)) (node (node (lf 52229017165847) (lf 109962437656616) (lf 52229017165847) (lf 52229017165847)) (lf 11953940565911115702276) (lf 9371954918371161129118) (lf 9335178535360133824700)) (node (node (lf 31339370061833) (lf 139653412798566) (lf 31339370061833) (lf 31339370061833)) (lf 1044949476249731208) (lf 66527500755017) (lf 3277079))))) (node (node (node (node (node (lf 155655) (lf 3522845) (lf 155655) (lf 155655)) (node (lf 89464347826477860678582280) (lf 139654620758136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1695949) (lf 62129454227497)) (node (node (lf 7379454313395251101828) (lf 3342667) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695688745) (lf 114912724066449) (lf 69826438291535)) (node (node (lf 14295474325) (lf 3539321) (lf 14295474325) (lf 14295474325)) (lf 1548349) (lf 139103322218715) (lf 1859795)) (node (node (lf 122606218076311) (lf 131952670539816) (lf 122606218076311) (lf 122606218076311)) (lf 117111478853765) (lf 193520556818512) (lf 1720444884831944766))) (node (node (node (lf 13221568645) (lf 3457321) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 15906611405) (lf 136904835915945)) (node (node (lf 9961593105864873598982) (lf 3391835) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879653521) (lf 5704933395) (lf 1144046262788341934)) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (lf 12685058205) (lf 8265136760400524181660) (lf 16712130775)) (node (node (lf 55528357437477) (lf 1835104) (lf 55528357437477) (lf 55528357437477)) (lf 56630687948871) (lf 15504023779) (lf 17249067261))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 792713258540826760) (lf 3342691) (lf 792713258540826760) (lf 792713258540826760)) (lf 33538930286613) (lf 121510330785941) (lf 132507192107185)) (node (node (lf 102815008792731) (lf 98966515908636) (lf 102815008792731) (lf 102815008792731)) (lf 17114325179) (lf 52232909938719) (lf 2056315)) (node (node (lf 810742502202318980) (lf 123159530176596) (lf 810742502202318980) (lf 810742502202318980)) (lf 1035945575865442438) (lf 8707908163813707907236) (lf 17248952545))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 29139004465171) (lf 3309935) (lf 29139004465171) (lf 29139004465171)) (lf 1098981675319459988) (lf 999917328870719638) (lf 811091)) (node (node (lf 121506572181645) (lf 116558836432926) (lf 121506572181645) (lf 121506572181645)) (lf 17181409456) (lf 140202833862815) (lf 208915598884924)) (node (node (lf 126455515512999) (lf 136354475212896) (lf 126455515512999) (lf 126455515512999)) (lf 110514274869385) (lf 9076843046387410583718) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3326241) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 1679437) (lf 66528037642313)) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695639569) (lf 132506252353737) (lf 13503584177088541343790)) (node (node (lf 99516339626117) (lf 3375485) (lf 99516339626117) (lf 99516339626117)) (lf 33538661785629) (lf 139103053766813) (lf 16980582645)) (node (node (lf 855771350710796430) (lf 1474612) (lf 855771350710796430) (lf 855771350710796430)) (lf 125908377182341) (lf 1585320401457250336) (lf 141304358887615))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 1695823) (lf 132506789388457)) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (lf 8855234388183685070992) (lf 14698586323) (lf 1974385)) (node (node (lf 963857191810515078) (lf 98965710602256) (lf 963857191810515078) (lf 963857191810515078)) (lf 16980091037) (lf 9298167940976408625308) (lf 2039929)) (node (node (lf 55528894341157) (lf 2031736) (lf 55528894341157) (lf 55528894341157)) (lf 12027736550504854511622) (lf 59930430971973) (lf 141304358904033))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 16040714439) (lf 62129722662989)) (node (node (lf 936845489248239752) (lf 3457381) (lf 936845489248239752) (lf 936845489248239752)) (lf 11363446580124630417428) (lf 1098999269653364884) (lf 141303419347121)) (node (node (lf 981886983952629915) (lf 117658213859356) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551866527) (lf 69825364418591) (lf 8523833435)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (lf 57729796874311) (lf 1892455) (lf 3195139))) (node (node (node (lf 11342520455) (lf 3227975) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 62127843385361) (lf 139104127590605)) (node (node (lf 46731190509573) (lf 3441009) (lf 46731190509573) (lf 46731190509573)) (lf 4094124083) (lf 9076798001593970114710) (lf 2023669)) (node (node (lf 990895282651873428) (lf 126454441230366) (lf 990895282651873428) (lf 990895282651873428)) (lf 55531042054213) (lf 140202699579599) (lf 141304224653533)) (node (node (lf 26940786663461) (lf 131956697071716) (lf 26940786663461) (lf 26940786663461)) (lf 128106595131529) (lf 62129454243941) (lf 3326223)))) (node (node (node (node (lf 4630585349) (lf 3260709) (lf 4630585349) (lf 4630585349)) (lf 128104984289417) (lf 5167947789) (lf 132506789404901)) (node (node (lf 95118293082253) (lf 3490133) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 8855446076609906966728) (lf 132507192058031)) (node (node (lf 7822230220957683957892) (lf 3473789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11658617006051033448476) (lf 139103322218701) (lf 16980549861)) (node (node (lf 999903581552427150) (lf 126455917625396) (lf 999903581552427150) (lf 999903581552427150)) (lf 1026937276964839556) (lf 123709958095056) (lf 9445881521099734106302))) (node (node (node (lf 1105927) (lf 3440943) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 6375989319) (lf 136905372803273)) (node (node (lf 113810124955783) (lf 3440993) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 1744981) (lf 62129722499121)) (node (node (lf 1228948) (lf 123154966773776) (lf 1228948) (lf 1228948)) (lf 9298010295745849426076) (lf 53332690034719) (lf 206716307046456)) (node (node (lf 125905692598437) (lf 123158724870216) (lf 125905692598437) (lf 125905692598437)) (lf 127008023060679) (lf 13134550210374361710628) (lf 141304224751841))) (node (node (node (lf 11208417415) (lf 3309885) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 16040714383) (lf 62129722466349)) (node (node (lf 3422740499) (lf 3408231) (lf 3422740499) (lf 3422740499)) (lf 103915996881045) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 33537319477275) (lf 131951865233436) (lf 33537319477275) (lf 33537319477275)) (lf 17248542909) (lf 123710025195735) (lf 16980599003)) (node (node (lf 56628003266567) (lf 126458199326806) (lf 56628003266567) (lf 56628003266567)) (lf 12101532530700077023300) (lf 13208364209916567371846) (lf 3293443))) (node (node (node (lf 110510650499205) (lf 3408201) (lf 110510650499205) (lf 110510650499205)) (lf 11745419407) (lf 123709085573321) (lf 1135039063399170220)) (node (node (lf 10537312403) (lf 3391859) (lf 10537312403) (lf 10537312403)) (lf 94905178124558541550665754) (lf 14967087323) (lf 2007219)) (node (node (lf 34636831121435) (lf 139648580960286) (lf 34636831121435) (lf 34636831121435)) (lf 55531042021381) (lf 9371954918371161194702) (lf 9445872513900345131196)) (node (node (lf 26940786663433) (lf 131956831289446) (lf 26940786663433) (lf 26940786663433)) (lf 8560226109437932765320) (lf 66528037642343) (lf 3293461)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3227943) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044928033423917192) (lf 14027432077) (lf 136905372803303)) (node (node (lf 774704907479523460) (lf 3424599) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318390276241) (lf 8855446076609772716176) (lf 140203773452495)) (node (node (lf 1252017190627065862) (lf 3408255) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 16980091067) (lf 121510330736797) (lf 16443547829)) (node (node (lf 53328528777233) (lf 139650057355316) (lf 53328528777233) (lf 53328528777233)) (lf 43435608825863) (lf 140752589652176) (lf 9408965512754617893054))) (node (node (node (lf 1543626759) (lf 3309875) (lf 1543626759) (lf 1543626759)) (lf 7315234853) (lf 6375989263) (lf 9150666052579048063176)) (node (node (lf 927837191354310790) (lf 3539297) (lf 927837191354310790) (lf 927837191354310790)) (lf 33538661834789) (lf 186922681647124) (lf 13577312605488242360368)) (node (node (lf 1269787) (lf 138548129792016) (lf 1269787) (lf 1269787)) (lf 1432179320012783646) (lf 69825498701903) (lf 140754200477940)) (node (node (lf 99517413499013) (lf 136352864600136) (lf 99517413499013) (lf 99517413499013)) (lf 118211393151111) (lf 128108474179749) (lf 17249050849))) (node (node (node (lf 1122313) (lf 3326271) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 62127843434569) (lf 13429788193594314162220)) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (lf 1098981675319574692) (lf 1540282755446259734) (lf 9445818463007429755056)) (node (node (lf 10478020865789331144716) (lf 92369580261406) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 140750240579760) (lf 140202833862871) (lf 2072701)) (node (node (lf 127005338443943) (lf 139652339056726) (lf 127005338443943) (lf 127005338443943)) (lf 12101532530700077023240) (lf 128108608413863) (lf 3416479))) (node (node (node (lf 11342585993) (lf 3162443) (lf 11342585993) (lf 11342585993)) (lf 16040452239) (lf 123709085573265) (lf 62129856897103)) (node (node (lf 117108525670547) (lf 3424633) (lf 117108525670547) (lf 117108525670547)) (lf 16845889723) (lf 14698569883) (lf 2023603)) (node (node (lf 52231030448159) (lf 117659019165736) (lf 52231030448159) (lf 52231030448159)) (lf 117111747322053) (lf 9371954918370892693662) (lf 9445872510601273245884)) (node (node (lf 57728186064937) (lf 136355548954736) (lf 57728186064937) (lf 57728186064937)) (lf 647245) (lf 66527500754985) (lf 3326231))))) (node (node (node (node (node (lf 141838207991812) (lf 3522847) (lf 141838207991812) (lf 141838207991812)) (node (lf 89464347826477860678565896) (lf 139654889193596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1794253) (lf 66527500738633)) (node (node (lf 1155085) (lf 3359055) (lf 1155085) (lf 1155085)) (lf 62125695688721) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 12147925125) (lf 3187075) (lf 12147925125) (lf 12147925125)) (lf 33539064504349) (lf 123709890977949) (lf 1859763)) (node (node (lf 122608365592731) (lf 136350717116456) (lf 122608365592731) (lf 122608365592731)) (lf 125907571875973) (lf 1585320401457250336) (lf 1720444884026638398))) (node (node (node (lf 10000375941) (lf 3522857) (lf 10000375941) (lf 10000375941)) (lf 483375) (lf 14832738445) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 3440987) (lf 87420906365063) (lf 87420906365063)) (lf 16174686377) (lf 6107619411) (lf 1080995317645164718)) (node (node (lf 14429642887) (lf 85771570872336) (lf 14429642887) (lf 14429642887)) (lf 16980091061) (lf 9298167940976811344028) (lf 17114783975)) (node (node (lf 29139809902597) (lf 1867876) (lf 29139809902597) (lf 29139809902597)) (lf 56630687883271) (lf 1876069) (lf 141304358969585))) (node (node (node (lf 9597689991) (lf 3473717) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 936828446616682632) (lf 3375461) (lf 936828446616682632) (lf 936828446616682632)) (lf 33538661720085) (lf 121510330671253) (lf 132507192074417)) (node (node (lf 120407194837147) (lf 1277980) (lf 120407194837147) (lf 120407194837147)) (lf 12819226783) (lf 69825364451359) (lf 8523849851)) (node (node (lf 1026919682631073957) (lf 125358553464916) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1646665) (lf 9003056068993060733092) (lf 9482770506747171700960))) (node (node (node (lf 9740205138888510980100) (lf 3293509) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449600047) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 46731190509587) (lf 3342703) (lf 46731190509587) (lf 46731190509587)) (lf 66524279119913) (lf 1108007568553951382) (lf 811059)) (node (node (lf 121508719730837) (lf 117658348077086) (lf 121508719730837) (lf 121508719730837)) (lf 1613893) (lf 140202699612375) (lf 1711436586065690684)) (node (node (lf 126455112851590) (lf 138553498501216) (lf 126455112851590) (lf 126455112851590)) (lf 128107132035271) (lf 9076870068535266164902) (lf 3383707)))) (node (node (node (node (lf 9798992004) (lf 3178789) (lf 9798992004) (lf 9798992004)) (lf 97318121808009) (lf 5436448837) (lf 66528037642281)) (node (node (lf 86321394720901) (lf 3391829) (lf 86321394720901) (lf 86321394720901)) (lf 11216124826914795126800) (lf 123709085524113) (lf 13503584176538181550126)) (node (node (lf 117108525670533) (lf 3391869) (lf 117108525670533) (lf 117108525670533)) (lf 68723570810925) (lf 123709890928845) (lf 16712114405)) (node (node (lf 999886538786652302) (lf 109963242962996) (lf 999886538786652302) (lf 999886538786652302)) (lf 954875284611965060) (lf 193520556703776) (lf 141304358756543))) (node (node (node (lf 13221666949) (lf 3260715) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 5436465223) (lf 136904835899593)) (node (node (lf 113810124972175) (lf 3342687) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 14295916691) (lf 62129856946257)) (node (node (lf 10134659209) (lf 1179664) (lf 10134659209) (lf 10134659209)) (lf 139100905971885) (lf 1826911) (lf 25233924200)) (node (node (lf 10773132750418941878276) (lf 2064508) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 118211393167559) (lf 59930162274341) (lf 17249067249))) (node (node (node (lf 10134610055) (lf 3178813) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 13893165199) (lf 62129722662957)) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 1098995421161226388) (lf 141303419314385)) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551768223) (lf 69825364353055) (lf 8523833403)) (node (node (lf 25841275035655) (lf 138552693194836) (lf 25841275035655) (lf 25841275035655)) (lf 44535120453641) (lf 61029942616135) (lf 3227907))) (node (node (node (lf 13490004103) (lf 3260743) (lf 13490004103) (lf 13490004103)) (lf 11879702671) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (lf 8254890043) (lf 1794139) (lf 2056437)) (node (node (lf 990895282651873420) (lf 131951999451166) (lf 990895282651873420) (lf 990895282651873420)) (lf 46734143692805) (lf 122609976598687) (lf 141304224653501)) (node (node (lf 31338833174565) (lf 136354743648356) (lf 31338833174565) (lf 31338833174565)) (lf 128107132035209) (lf 66527500755045) (lf 3522833)))) (node (node (node (node (lf 4630618117) (lf 3309861) (lf 4630618117) (lf 4630618117)) (lf 792726454291169416) (lf 14027432133) (lf 136904835916005)) (node (node (lf 112710479126669) (lf 3539285) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 8855378520966094717072) (lf 140203907735759)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 11658900734477227884572) (lf 123709890863261) (lf 16980549845)) (node (node (lf 18144022470673) (lf 131953475846196) (lf 18144022470673) (lf 18144022470673)) (lf 1630279) (lf 140752589668572) (lf 9445881521099733975230))) (node (node (node (lf 1543577607) (lf 3522863) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 7449731143) (lf 136905372803241)) (node (node (lf 113811198828687) (lf 3473761) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 46734814781461) (lf 13577312605488510992464)) (node (node (lf 10067542152) (lf 125353990062096) (lf 10067542152) (lf 10067542152)) (lf 1564735) (lf 53332690001999) (lf 206716307046456)) (node (node (lf 99517145063557) (lf 125357748158536) (lf 99517145063557) (lf 99517145063557)) (lf 118210990497927) (lf 13134568226422339960868) (lf 17249050873))) (node (node (node (lf 13355901063) (lf 3326269) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 68726792429645)) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (lf 134702859460773) (lf 1540282755446358086) (lf 8892402629997261095088)) (node (node (lf 33537051025429) (lf 136349911810076) (lf 33537051025429) (lf 33537051025429)) (lf 17248542897) (lf 140202833862875) (lf 16980598971)) (node (node (lf 1324083581899038726) (lf 131955757547606) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 12101424440460528091144) (lf 13208364209916567371814) (lf 3326211))) (node (node (node (lf 11342520453) (lf 3424585) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 132505178595529) (lf 1135037413527748780)) (node (node (lf 12147925139) (lf 3252619) (lf 12147925139) (lf 12147925139)) (lf 12819341499) (lf 14832853147) (lf 2056439)) (node (node (lf 52229017165851) (lf 98967321215016) (lf 52229017165851) (lf 52229017165851)) (lf 11953868503918762827780) (lf 8265145767599913156766) (lf 9445872513900345000124)) (node (node (lf 31338833174537) (lf 136354877866086) (lf 31338833174537) (lf 31338833174537)) (lf 1044945627757707400) (lf 62129454243913) (lf 3326229)))) (node (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 14832738501) (lf 132506789404873)) (node (node (lf 918828891648401540) (lf 3473751) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 1728595) (lf 140203773452463)) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (lf 139100906021045) (lf 139103053717661) (lf 16443416757)) (node (node (lf 1297054836638056464) (lf 1638472) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 56630687899719) (lf 1859683) (lf 141304359002361))) (node (node (node (lf 4764852231) (lf 3326259) (lf 4764852231) (lf 4764852231)) (lf 4094009357) (lf 7449731087) (lf 9150666052579048063144)) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (lf 33538661834773) (lf 1531270608053633044) (lf 13577312604388730732592)) (node (node (lf 32437673631771) (lf 139647641436176) (lf 32437673631771) (lf 32437673631771)) (lf 1432213954964701214) (lf 53332689936415) (lf 136905708437736)) (node (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (lf 127008023044231) (lf 130307497435301) (lf 141303956250849))) (node (node (node (lf 40133315338247) (lf 3350935) (lf 40133315338247) (lf 40133315338247)) (lf 7449485359) (lf 62128917192783) (lf 13429788191944442740780)) (node (node (lf 14161240211) (lf 3342701) (lf 14161240211) (lf 14161240211)) (lf 1098981675319574676) (lf 12617996332616565440534) (lf 1007715)) (node (node (lf 10478020867438799912972) (lf 98966650126366) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 17181425852) (lf 123710025162911) (lf 68727732019261)) (node (node (lf 127004935774343) (lf 125359358771296) (lf 127004935774343) (lf 127004935774343)) (lf 12101532530700077006856) (lf 9076870068535266394310) (lf 3449251))) (node (node (node (lf 13490069641) (lf 3195211) (lf 13490069641) (lf 13490069641)) (lf 8781505959783715618958) (lf 132505178595473) (lf 62129856897071)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (lf 12550824091) (lf 16846119067) (lf 2056419)) (node (node (lf 52228882882575) (lf 123156577386536) (lf 52228882882575) (lf 52228882882575)) (lf 125907840344261) (lf 9371950412022486253726) (lf 2089087)) (node (node (lf 89464347826477860678582308) (lf 138554572243056) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 745549) (lf 57731273269289) (lf 3375389))))) (node (node (node (node (node (lf 1106053) (lf 3211553) (lf 1106053) (lf 1106053)) (lf 97318121824421) (lf 1794255) (lf 66527500738601)) (node (node (lf 24740957921293) (lf 3178833) (lf 24740957921293) (lf 24740957921293)) (lf 26941055115281) (lf 123709085556881) (lf 13503584177088541540430)) (node (node (lf 14295408773) (lf 3219847) (lf 14295408773) (lf 14295408773)) (lf 68723570860085) (lf 139103053766869) (lf 1728691)) (node (node (lf 105014031999119) (lf 138549740404776) (lf 105014031999119) (lf 105014031999119)) (lf 125908377247941) (lf 193520556818464) (lf 14093884496544365527102))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (lf 163831125229612) (lf 15906480269) (lf 136905372803301)) (node (node (lf 96216999387271) (lf 3211615) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 5839151123) (lf 1144046262788145326)) (node (node (lf 118208171532435) (lf 86871082516496) (lf 118208171532435) (lf 118208171532435)) (lf 12684992669) (lf 9298167940976811278492) (lf 17114783959)) (node (node (lf 55528894308389) (lf 1884262) (lf 55528894308389) (lf 55528894308389)) (lf 12027664488512367419398) (lf 59930162520133) (lf 141304358969569))) (node (node (node (lf 10134560903) (lf 3506485) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 14027448463) (lf 1941613)) (node (node (lf 936845489248256140) (lf 3391845) (lf 936845489248256140) (lf 936845489248256140)) (lf 11363464596172608782372) (lf 1098999269653364932) (lf 132507057856721)) (node (node (lf 102814874558611) (lf 109961632350236) (lf 102814874558611) (lf 102814874558611)) (lf 17114325167) (lf 69825364418639) (lf 8389615707)) (node (node (lf 1026915284316102788) (lf 126458065109076) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 44535120453701) (lf 9003074083391570215076) (lf 3162371))) (node (node (node (lf 9731907719) (lf 3342661) (lf 9731907719) (lf 9731907719)) (lf 91277957943850287122137102) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 46732801122323) (lf 3375473) (lf 46732801122323) (lf 46732801122323)) (lf 1531963) (lf 1108003719927611542) (lf 679987)) (node (node (lf 846763051944411276) (lf 123155906297886) (lf 846763051944411276) (lf 846763051944411276)) (lf 46734412161093) (lf 122610245099679) (lf 208915598770236)) (node (node (lf 126455515504774) (lf 139653010145376) (lf 126455515504774) (lf 126455515504774)) (lf 128106595147913) (lf 9076870067985174806694) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 7315529805) (lf 62129453998121)) (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (lf 11879702697) (lf 132505178546321) (lf 140203907735783)) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (lf 68723570810909) (lf 139103322218709) (lf 16712114389)) (node (node (lf 999903581552459926) (lf 123157382692916) (lf 999903581552459926) (lf 999903581552459926)) (lf 1026932878649892996) (lf 141302345474257) (lf 140203773386943))) (node (node (node (lf 13221798021) (lf 3309867) (lf 13221798021) (lf 13221798021)) (lf 12483674284) (lf 6376005711) (lf 136904835899561)) (node (node (lf 113811198713999) (lf 3375457) (lf 113811198713999) (lf 113811198713999)) (lf 3557187603) (lf 14698602707) (lf 62129856913489)) (node (node (lf 10067542152) (lf 109960827043856) (lf 10067542152) (lf 10067542152)) (lf 139100905971869) (lf 53332690034775) (lf 206716307046456)) (node (node (lf 10773348927599370608644) (lf 2080894) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 127007486189767) (lf 13134568226422340206660) (lf 17249067233))) (node (node (node (lf 11208351879) (lf 3244349) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 16040845519) (lf 68727060930637)) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608667668) (lf 9003002017000365523092) (lf 132506789224625)) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (lf 1144019321196232862) (lf 105785658228184424664121374) (lf 13946306041455445753914)) (node (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 57729796874309) (lf 61029808365607) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 3342663) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 101553901283135817486237712) (lf 1135039063399366828)) (node (node (lf 46732801122309) (lf 3482023) (lf 46732801122309) (lf 46732801122309)) (lf 4228341787) (lf 8255168603) (lf 2007267)) (node (node (lf 990895282651824268) (lf 136350046027806) (lf 990895282651824268) (lf 990895282651824268)) (lf 55530236715013) (lf 140202699579551) (lf 139104127525053)) (node (node (lf 22542605918217) (lf 138553766936676) (lf 22542605918217) (lf 22542605918217)) (lf 1044949476249747652) (lf 57731273498697) (lf 3178773)))) (node (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 14832771277) (lf 128108608659657)) (node (node (lf 112710479093893) (lf 3359063) (lf 112710479093893) (lf 112710479093893)) (lf 16174686383) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 47830836371475) (lf 3359103) (lf 47830836371475) (lf 47830836371475)) (lf 12685107381) (lf 139103322218653) (lf 16980549813)) (node (node (lf 53328528793629) (lf 136351522422836) (lf 53328528793629) (lf 53328528793629)) (lf 47834058006599) (lf 1153045214564942032) (lf 9445881521099197104318))) (node (node (node (lf 2617319431) (lf 3178801) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 5302181903) (lf 132506789159081)) (node (node (lf 783713206245908614) (lf 3490145) (lf 783713206245908614) (lf 783713206245908614)) (lf 12550824083) (lf 186922681647172) (lf 13577312605488510992432)) (node (node (lf 1228936) (lf 131951059927056) (lf 1228936) (lf 1228936)) (lf 69823216705567) (lf 69825498701911) (lf 1153058410315284712)) (node (node (lf 125906229469349) (lf 126457259802696) (lf 125906229469349) (lf 125906229469349)) (lf 127007083520135) (lf 130307766132933) (lf 141304224686305))) (node (node (node (lf 13356032135) (lf 3211583) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1712209) (lf 68726792429613)) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (lf 134702859460757) (lf 1540282755446358038) (lf 9445818464107209818288)) (node (node (lf 33537319477269) (lf 138548935098396) (lf 33537319477269) (lf 33537319477269)) (lf 17248526513) (lf 123710025195679) (lf 17114816731)) (node (node (lf 1324114368627269638) (lf 136353804124246) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 99135754491495030974873608) (lf 13208337187768711561254) (lf 3350935))) (node (node (node (lf 13490004101) (lf 3457353) (lf 13490004101) (lf 13490004101)) (lf 12819226767) (lf 114912858284177) (lf 1957999)) (node (node (lf 14295408787) (lf 3375481) (lf 14295408787) (lf 14295408787)) (lf 12685107355) (lf 14967070931) (lf 2023651)) (node (node (lf 34636831121431) (lf 1376296) (lf 34636831121431) (lf 34636831121431)) (lf 11953940561512800755716) (lf 9371954918371161194654) (lf 9445872513899808129212)) (node (node (lf 31339370061861) (lf 138553901154406) (lf 31339370061861) (lf 31339370061861)) (lf 1044949476249747592) (lf 62129454243881) (lf 3211543)))) (node (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 15906480325) (lf 132506789404841)) (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 5839167571) (lf 140203773255855)) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (lf 139100906021021) (lf 139103053652125) (lf 17114800375)) (node (node (lf 1351717) (lf 1736788) (lf 1351717) (lf 1351717)) (lf 47833655336967) (lf 6913040483) (lf 141304359002353))) (node (node (node (lf 2617434119) (lf 3375413) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 100949364644900102929432590) (lf 8855486620552901755048)) (node (node (lf 82209907429028706310520840) (lf 3228003) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 29140480991253) (lf 1531270608053633044) (lf 132507192107241)) (node (node (lf 50029859676187) (lf 86871887822876) (lf 50029859676187) (lf 50029859676187)) (lf 1432213954964602910) (lf 69825498701855) (lf 140754200477928)) (node (node (lf 125905692565637) (lf 139651399532616) (lf 125905692565637) (lf 125905692565637)) (lf 963883583378350214) (lf 9003074085041039229124) (lf 17249018097))) (node (node (node (lf 40134925950983) (lf 3547567) (lf 40134925950983) (lf 40134925950983)) (lf 4228243495) (lf 53331750412305) (lf 139104396091621)) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1098977826827436180) (lf 122609976533143) (lf 1007699)) (node (node (lf 103914386186381) (lf 1294366) (lf 103914386186381) (lf 103914386186381)) (lf 140750240579760) (lf 140202833862863) (lf 208915598884972)) (node (node (lf 127005338427527) (lf 126458870415456) (lf 127005338427527) (lf 127005338427527)) (lf 114912455614661) (lf 9076870068535266394278) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 3244363) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 123709085556937) (lf 69826572574799)) (node (node (lf 10537312389) (lf 3473785) (lf 10537312389) (lf 10537312389)) (lf 16845856923) (lf 9224371956933029675162) (lf 2056403)) (node (node (lf 86440483642843358226989070) (lf 125355600674856) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 112713432342661) (lf 1843297) (lf 1720444884832075870)) (node (node (lf 89464347790445215167578120) (lf 139654083887216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 745551) (lf 66528037642341) (lf 3440925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1352503c39d09a9 0x26a2504c3a30a6a 0x28364d38a0b8be6 0x283e03380710019) (w 0xb6616c86f305c5 0x1e0a085c10b036a 0x127c26b4a118e8a 0x92412581669427)) (q (w 0x1d7c36f84b6942b 0x1f7c4888891142f 0x16d446488cb0fba 0x2866324836b0c02) (w 0xd0e1a18347045d 0xfca50dc6df0f05 0x1dc0064a1d8c4a 0x1ebc2cd4a1f80da))) (q (q (w 0x288e48788c69443 0x108404e4a2591d2 0x1dec3768776944f 0x1dee19182dc8eef) (w 0x28a6393856b09c1 0x2432515c919112d 0x28be4588a2d921e 0x28ce2c38a318ebe)) (q (w 0x170e2e186ef0b91 0x1e022e4c27b0171 0x1bfc3c84a358cf2 0xb41c74a378df2) (w 0x131c265865f1473 0x12ac38a87530ee2 0x5bc17b814e9477 0x155c2044a3d82d2)))) (q (q (q (w 0x1b9c26b4a3f8ac2 0x290e2aa84089483 0x1bc42644a458abe 0x1bfc26544c989a2) (w 0x1dc2268c7150ee2 0x12ea523c7150ea2 0x1c9c2724a49893e 0x32526c1231497)) (q (w 0x245a527c0f5020a 0x294e4858a519232 0x1d142a587630f06 0x474090800c94ab) (w 0x138c37c84e894af 0x13a62ac83ad09c7 0x44608883830999 0x1d7c52cca2d11d1))) (q (q (w 0x197c4c84a5b8d6a 0x27924ccc9951332 0x1dc252ec7b50f82 0x1ed439d8a5f8dea) (w 0xd041a2822e94c3 0x29962cf85d294c7 0x299e48b891911ed 0x1e8c3ba4a698e62)) (q (w 0x4242654a6b8ea2 0x29be48c888a94db 0x12e625c8a71912e 0x2812539c49f09aa) (w 0x1cfa53ac7a90f6a 0x21f23a0c7410dd6 0xd240c54a77920e 0xc9438b8a6a94f3))))) (q (q (q (q (w 0x29f648c88ae94f7 0x23c43744a7f922e 0x1ebc2ca48f18fca 0x28043d18a029503) (w 0x23bc44e4a7594ea 0x18e43a04a8391ae 0x26ac543c99d150b 0x2a2e37185b29513)) (q (w 0x2232546ca8912ed 0x2a464588a8f921e 0x225a549c6310b7d 0x2a5626a8a7d94fa) (w 0x178a54bc7e5107d 0x22e445b4a998766 0x139a54dc589116f 0x1c2c39d4a9d8766))) (q (q (w 0x2a8647e888e953f 0x1354551c6df0efd 0x2a9e3f08920954b 0x2aa62608a910b09) (w 0x1dca555c37b098d 0x1c745364aad8ea2 0x2abe1da84e294db 0x46a558c9191215)) (q (w 0x18cc3a047f78fee 0x2ad637d82dc9567 0x132255bc299045d 0xa941b14ab986f6) (w 0x2af6245859a9577 0x2afe4d881091319 0x267a473c91911cd 0x272a560c98b0212)))) (q (q (q (w 0x1dda4cbc9970212 0x1f844004ac38cbe 0xc2c18282269003 0x1c2c38a89ca958b) (w 0x20bc4558880958f 0x8ba564c2270802 0x2b2e18d83290d2e 0xb72566c7230e75)) (q (w 0x10f45524acf856a 0x18e439e4437886e 0x2a96152835a887b 0xb62568c3b50019) (w 0x1b841664ad38362 0x2b5e34b86d295ab 0xd241b04ad98cbe 0x89c3eb883095b7))) (q (q (w 0x2b7625484ca9063 0x16ca56fc34306b5 0x1c5c3ba4ae18dca 0x1d541174ae3865e) (w 0x29362b78a4c95cb 0x2b9e284851b0811 0x2ba61fa841507ed 0x8ba3fdc7d70ff5)) (q (w 0x243c4204aeb8482 0x147c332877695db 0x224c45c884695df 0x232c477889095e3) (w 0x2bd62d984bd15e7 0x12fa57bca910b19 0x2bee1668af98dce 0x224a57bcaf70981)))))) (q (q (q (q (q (w 0xa9410f4afd9172 0x2c06323877695ff 0x23e2581c8fd11f5 0x1cc425e8b05951e) (w 0x154c5574b07893e 0x2c2e28084089613 0x15742714b0d8a1a 0x2c4648c88d0961f)) (q (w 0x1b4a589c74b0f05 0x20bc1134b158cbe 0x2c6638f873a962f 0x245a58dc5151489) (w 0x9c41a748e791ce 0x239c3c04b1d85ea 0x18940ee821c963f 0x1f7e3ef88fe9643))) (q (q (w 0x1022571c51715c5 0x11242798b23883a 0x1a92592c5990b36 0x1e443ca8b2784f2) (w 0x10245228b298eae 0x1cb2595c47308fe 0x6c410f4b2d960a 0x286c26b4b2f8532)) (q (w 0x22bc3f28897122e 0x47c00647e58b16 0x4e2599c1251663 0x295c4b14b358202) (w 0x1f9629b87e4966f 0x2ce631b82a50439 0x244259dc32b06c5 0x146c55c4b3d91fa)))) (q (q (q (w 0x2d0607b800c967f 0x1f409b4b43820e 0x2d1e387873c968b 0x2d2607f80f30019) (w 0x4e25a5c7a9139d 0x107c3394b4d81fe 0x2d461c085c4969f 0x226a5a9c6e70591)) (q (w 0x135448e8b5591fa 0x2d6647e887496af 0x89a5adc7510f21 0x1f325aec3370672) (w 0x144158b5f91ea 0x1714126867296c3 0x93410f4b638b7e 0x8ba5b2c673048e))) (q (q (w 0x21fa5b3c31d065a 0x2d7e200800516be 0x1d8a518ca310b05 0x2da62c68a2f945e) (w 0x16c25b5c8f510fd 0x14dc26a4b6d8dba 0x2234487887296df 0x51428584fe96e3)) (q (w 0x2dd633585be96e7 0xc7e18f8331045d 0x1f52198ca7f0f05 0x1b2c5a747d58fae) (w 0x170410f85c5048e 0x1b8c2d746cb836e 0x1f6c44688c7096e 0x2d3e45b85828faf))))) (q (q (q (q (w 0xd942df4b779242 0x22e444f4b79896e 0x3e607c8ace913f 0x2b3e19a87430f05) (w 0x1d7a5bdc1a703f9 0x3b425d4b7d8e8a 0x69c30485b296ff 0x2a5654a85869703)) (q (w 0x26a25c1c30306bd 0x10225c2c9a50c92 0x1b6436984410cd2 0x2e265178586970f) (w 0x2e2e36c82470da1 0x19d25c6ca7d0b0d 0x8ba5c7c6d11716 0x22e443c4b918eb2))) (q (q (w 0x2e561938a629727 0x162a5cbc36306c2 0xecc4ce4b9988da 0x127c1b589a11737) (w 0x12da5cec4bb0982 0x1c4439c4b9f86d6 0x2e8e55089109743 0x191c1b2875f0982)) (q (w 0x12ea5d2c5c10b8a 0x224c5d3c7630dbe 0x211c3ee87e11222 0x2e744d247e19086) (w 0x1f3c3e680049087 0x2e7638685be8f9f 0xf562608b7107a9 0x127c25d8a7116dd)))) (q (q (q (w 0x9c4134835a9753 0xb2c37384ba9757 0x1b6420c8674975b 0x50c0c74baf8da6) (w 0x2ece18187629763 0x2ed64da86491371 0x2ede4c6836b1321 0x26725dcc83111c9)) (q (w 0x1d7a5ddc9a506d6 0x115c36a4bbd8822 0x20963f18824977f 0x8ba5e0c2b50019) (w 0x183c1ed4bc383b6 0x50c0b64bc588ce 0x1f8e3f18848978f 0x2e143ee89110ebd))) (q (q (w 0x1f7642187bf111e 0x210e1b9836d1369 0xb22424cb61044d 0x119c1e9488f8fc2) (w 0x20ae415822696c3 0x1d7c5e4cba30975 0x12ec36f875e9797 0x2f3e36e85ae979b)) (q (w 0x8ba5e8c87f0801 0x1b7c3b14bd3862e 0x1f6c446890d096e 0x2f5e47788ec97ab) (w 0x18041e94bd9916a 0x51427f4bdb86d6 0x21ca5eec7570ad2 0x2be41654bdf9446))))))) (q (q (q (q (q (q (w 0x2f864878841111a 0x21da5f1c24905b9 0x2dc425e487791de 0x119c236892e97cb) (w 0x2fa6046816e97cf 0x1e0a5f5c66d0b81 0x1f1c0024bed8dc2 0x5040c747c78f92)) (q (w 0x208e47788228f93 0x12da5f7c5690f35 0x2e345b74bf186ca 0x1d443c94b8d8a6e) (w 0x2fd624f8b6e97e7 0x325fbc53f12c5 0xe2c2e24bf98046 0x2ff6017800c97f7))) (q (q (w 0x1d8a5ffc14102d5 0x300e1648c018dc2 0x1f6e3ed8841121a 0x1322420c467137d) (w 0x14dc4c44c058716 0x211c601497b92f6 0x1ed439c4c07922a 0x302e0768ba89813)) (q (w 0x132a606c115025d 0x1c846044c0f8a3a 0x26b2608c9ad0bb6 0x30466088c138e16) (w 0x223e18780ed111d 0x160c4d084671735 0x243c44c88b117ea 0x2e144d4875f121a)))) (q (q (q (w 0x1d141ca853f0f7e 0x243c44c8bf4982b 0x1d7c091890d1342 0x1efc0708b850266) (w 0x267c38683950fba 0x30544af87450e1e 0x1c34608899f135e 0x65c5c447dd8e1e)) (q (w 0x19243af4c11861e 0x176c390873c982b 0x2ee434447dd8fba 0xc1c21882651773) (w 0x1dfc508823f0d5a 0x24743af87630b06 0x246447e890b115e 0x1d145fa88971136))) (q (q (w 0xbfc17e8708912f 0xbfe29b889685fb 0x1c26328830d0ec1 0x229a44bca7d0b05) (w 0x15462a8840114ee 0x136244dc0810271 0x1ea43ee4a77822a 0x305e388873c8fbb)) (q (w 0x64c0c8811d0299 0x306e48a8c149833 0x28c25e9c32117a5 0x1c8439f4c1d8e8a) (w 0x1cfe3ee85db8bb6 0x1f763bf88e70d6d 0x176c39f87c113cd 0x308641281fc983f))))) (q (q (q (q (w 0x307a611c4a90999 0x16c22edc5db0f52 0x30961658c1f8dca 0x309e36c84190da5) (w 0x71a614c2730175 0x2e1435c4c2b8482 0xfc41928457135a 0xac017802105ba)) (q (w 0x1d82616c9a9038e 0xc944d68745170a 0x9041b14c2f8606 0x30bc16d8c2d1863) (w 0x30b64d7891111d6 0xb740158c31038d 0x2c7e58f86b6985f 0x1364618c6e30ba5))) (q (q (w 0xd7414a8bd29867 0x1be42634c3586c2 0x30e6287873b186f 0x16e63b985b905b5) (w 0x1d0439d86f50df6 0x152c4af4c3b8e22 0xd743368342987b 0x30fe3a883250ee6)) (q (w 0xd741b1829f0685 0xb6c38285c69883 0xd8c1a181bd048e 0x90416d4c4386ba) (w 0x311612387730e02 0xd7461781bd14c5 0x11ac1ed4c4785b6 0x312e33c877e9893)))) (q (q (q (w 0x4f609e813f1591 0x31363bf88e70d75 0x1cea627c8fd1239 0x314e3e08c518e1e) (w 0x1ce2553caa71421 0x3156390861b0f7a 0x262a62bc5a30bc5 0x90c1554c598e22)) (q (w 0x316e1b0835d04de 0x1c4462ec7c11599 0x318659e88c898bf 0x31962da8c638ec2) (w 0x1382633c55909c1 0xb62634c4af0aa6 0x12ea635c3630482 0x31be5098c6d94e2))) (q (q (w 0x31c618c8327045d 0x17543b08ab111a1 0x1d8a558c59f0c92 0x31ce3a28bc99792) (w 0x31d62ec8a8309b1 0x8ac15981c705b5 0x30be61782da98ef 0x1a9a63cc19f05b1)) (q (w 0x1a145644c7b8896 0x1b8c2eb4c7d8d06 0x3206310873c98ff 0x1adc475c8fd11d5) (w 0x4da641c5d511aa 0x19e45584c858092 0x29c426c4ab18e8a 0x127c1ce8a49190f)))))) (q (q (q (q (q (w 0x2b5656a87649913 0x167c33c86491905 0x4e401082de9907 0x289435b4c8b820a) (w 0xd82646c5b1144b 0x2f4c5318c8f852e 0x175a623cc470642 0x21cc46983d903ea)) (q (w 0x7d65c088c7121e 0x7d2648c7c10e81 0x2bea0fac59f06d6 0x174a57dc0ed061e) (w 0x155c0a64c938dba 0x325e23f859a992b 0x28fc60c4c998a26 0x8bc531836104da))) (q (q (w 0x327609f84f09937 0x327e25f8ba30ec9 0x16c2650c8fd1191 0x195c0d1876518c2) (w 0x540ca808a9947 0x222c0ad8159097e 0x16ec16f40158ffa 0x2bcc2d7408b899a)) (q (w 0x19240f68c8c82b7 0x7b633c859f1906 0x2b14200813f02b1 0x22ac47a882f10fe) (w 0x140ca87d30f9a 0x287c03e80cd125a 0xd941b8837307e2 0x251424f80ed097e)))) (q (q (q (w 0x143c28b895f133e 0x115c2cc859b147e 0x175435c898b039e 0x23a43ff8c2d1122) (w 0x243c47e88ef11a6 0x7a446388c91196 0x26a433c89a50b3e 0x30ba066cc99135e)) (q (w 0x3342d847cd864a 0x1f344c581a70b3e 0x245a066c9a503d2 0xab43c382cd152e) (w 0x1ffe1138b5d0e9a 0x327445089190029 0x2204200874b027e 0x20bc48288ab0fd2))) (q (q (w 0x257c2a587ff104e 0x267c64d849f01da 0x298412b850f0a06 0xc6c3388945045e) (w 0x1f0418183290656 0x268438f89af0dd6 0x191c3b940158e46 0x334325864d002a)) (q (w 0x19e439189a10dea 0x69c64c89af1352 0x1bec38f87cd1316 0x26940f487c10dd6) (w 0x26944d481ed135a 0xe944ce862d0c66 0x26bc4d083a3073a 0x1c7c64885e9072a))))) (q (q (q (q (w 0x152c53940cd8e46 0x18cc6238bbb12be 0xb7c4d480e11582 0xc844d681c703da) (w 0x262c6458c2f0f9a 0x26bc2f487c103d2 0x327463e47cd8b4a 0xb3432a86e7055a)) (q (w 0x229442285d30eca 0x23f447788d31222 0x231c46488cb121e 0x1ff23f4c7450b3e) (w 0x32740ac88a11232 0x1e1a09fc4a5027e 0x23f4417891d16ba 0x174c44088d51156))) (q (q (w 0x65409f8c7d0802 0xaa4199892d05ce 0x166422786d70542 0x1404204842b08f2) (w 0x19541b284c70a1a 0x1fa42d885b30c8e 0x69c15c859f1946 0x54418187450eb6)) (q (w 0x121451c47fd8a96 0x1bac2cd84c70996 0x8c1c747ff8df2 0x1be43758139099a) (w 0x5943fe8944905f 0x11e42cc8a3f12be 0x38428685010812 0x1e1c62788d48ffb)))) (q (q (q (w 0x16c432a8c7d0ba6 0xb9c0ca87e9027e 0xc3c1a7892d1946 0x251419a826b0552) (w 0x1ff4288835d06c6 0x28fc4af882f01c2 0x102423c85990a5a 0x267c3ff850d0a02)) (q (w 0x26a4319899d03ea 0x1be42f4874503da 0x1f042cf85a5135e 0x1c8c4d087cd034e) (w 0x4fe37586fb0e3e 0x7d44cf850f0ffd 0x16942f48633133a 0x140c215840885cf))) (q (q (w 0x19343b98a61002a 0x23142d886470c96 0x32642e988d11232 0xb9c4d4863f0cf2) (w 0x1f340d3813f135a 0x1f040f485a50b3e 0x1bd43758c910bd2 0x1c7c4d780cd0df6)) (q (w 0x166200ac7231342 0x135409fc4570a5a 0x16c439889907b6 0x4544468137121e) (w 0x127c0768c891492 0x262c1928c3a8f0f 0x145c4cf89450f0e 0x29da3c3c7c10a1e)))))))) (q (q (q (q (q (q (q (w 0x38448781331132 0x1d143b18c73121a 0x29bc48b47cd893e 0xcd407087811492) (w 0x1bec375835d05ba 0x1fa418187cc8fd3 0x2b0404547cd8e8a 0x1bac4c587cd133e)) (q (w 0x1dfa045c6fb0df2 0x23a448d86bb027e 0x14444cf413f8e8a 0xc3c16189451492) (w 0x243c446890d0ec6 0x26b43a2808b027e 0x26842f487c10f0e 0x19e4316899d0e46))) (q (q (w 0x1c7c4d786271352 0x4fe3a28c4c8117 0x23bc24f889d09a9 0x1ae461c88ed133e) (w 0x26b453086470b6e 0x166c2968457027e 0x26a433c808b0b2a 0x268400a89a50c4e)) (q (w 0x32442f487c1135e 0x334391871f0dd6 0xd8c1508a62802b 0x23bc46b408b86ba) (w 0x1e1e23c8598819b 0x1f043e6cc590e75 0x7d61ce81f48fd3 0x20be23c85590b31)))) (q (q (q (w 0x14542cd487f8812 0x14142ca48d7890a 0x235c43f890d8aa6 0x7d44a289a110ff) (w 0x23bc448884515f6 0xdac0d38b811196 0xf1431f85e9134a 0x167c4d24a3983d2)) (q (w 0x1c2c3f489ad1472 0x1fa63e0873b0e1a 0x1cec3878c91133e 0x267251cc7c1002a) (w 0xf0a51fc9a90c66 0xdfc00383f109be 0x59429481130806 0x4dc09c84f301aa))) (q (q (w 0x123403e85990b36 0x298603b8b4c82cb 0x251418780ed15a9 0x23bc28a8911108a) (w 0x23244658a4511fa 0x2cac2d885990b36 0x7b44d7898b034e 0x304c4d2859f0c92)) (q (w 0x1f0439d87110e1a 0x1aac31f899f0d56 0x1c343878a39147e 0x32442f480150e76) (w 0x1d8200ac7c103d2 0x544d341ed8c92 0x19dc1ca85e6802b 0x7fc35c83d70396))))) (q (q (q (q (w 0x166a51cc06308d6 0x1e4251fc5991636 0x121c35c8a450cee 0x2df44d78a3f08ae) (w 0x2bec4a28a39125a 0x23a44888891108a 0x23f4477882110e6 0x231c46488cb121e)) (q (w 0x26745dd8b850b6a 0x26940d3899f1352 0x186c2f48c131316 0x1bb43a086210c2a) (w 0x1cec388870f0dde 0x319235cc7210f82 0x2bea410c36b0c92 0x232a463c891108a))) (q (q (w 0x7c09948c991de 0x1c3439e4a39826e 0x29be3908615147f 0x1ef4539c61b0e81) (w 0x2b1608082d8952f 0x4dc09980f5141d 0x5635c801495ab 0xd8235cc8eb10e9)) (q (w 0x2f4c531887584d2 0xa7c5314af38642 0x9f257dc35d06c6 0x2bcc53182950156) (w 0x2bce57d832117a6 0xd0c5e9829f06c5 0xd8a58dcc35068e 0x30b63388b5d848e)))) (q (q (q (w 0x22e437288470599 0x12dc46588931702 0xdac46380ed11de 0x2cf447d4c2f834e) (w 0x1cb4623c763167b 0x23da627c745189b 0x1cb426d8c659456 0x299c3964c8d873a)) (q (w 0x1cb463284d69937 0xc02651c49f193b 0x326c5084ca58286 0x32a61b285b2994f) (w 0x32ae00f802105b1 0x5aa656c6770bb9 0x2c1425d4caf8286 0x1834659c72d1963))) (q (q (w 0x17ec4db4cb5893e 0x2fe42664cb78c22 0x78265cc707056a 0x32f61388cbb80a6) (w 0x32d63e18cb51351 0x1dca65fcb2d1491 0x19e44e34cc18cbe 0x127c4d04cc39392)) (q (w 0x38416c4cc5933e 0xc841b18cbf0482 0x2b8a663c7af0686 0x9ac5754ae38f76) (w 0x332602585e295d7 0xc841b1824105c5 0xb8c1598aea9997 0x32d2171c36305ba)))))) (q (q (q (q (q (w 0xc944d64cb581c2 0x333e480872c999b 0x133243cc8791172 0x11ec06248b98212) (w 0x27c026865f0556 0x4b452781c70812 0x144c281826b048e 0xd8c1ae82e305b6)) (q (w 0xc9457187750ee6 0x152c5534ae38f76 0xd0c25d89af1126 0xb6c1b180e10482) (w 0xcd424f86fb05c6 0xd0c52a89ae9127 0x2a9e19a83030642 0x2a9c16e8cb51125))) (q (q (w 0xc0c62748938df6 0x26bc16e860d154f 0x1f0c3d78cb51352 0x33466458b331342) (w 0x313c2968797135d 0xa5c4d4860d1946 0xd841818bd304de 0x26b44498cd106ba)) (q (w 0x2ccc4af89a115c6 0x1bd40f4811514ae 0x1352449c6fb1916 0x1e5c487852d1132) (w 0x29241ce826f111a 0x268466289a706c2 0x26bc39387250686 0xc0c1908bd3189e)))) (q (q (q (w 0x331630886f50966 0x26bc271852d194d 0x90465f83431342 0xd7416d8363066a) (w 0x331630886fb198a 0x269c2968679027d 0x2684235872909c6 0x1ebc65a89a9135e)) (q (w 0x24b40708cc50f86 0x1844527804b15aa 0x3d409b8a1f133a 0xaaa662c8930266) (w 0x9040e3826b0cbe 0x1dcc1ae82db06c6 0x33144d687bb064a 0x1bec645889315aa))) (q (q (w 0xaaa662c1e90dea 0x2b8c3b9865f15aa 0x8bc15982fb18ee 0xd8c082826b188a) (w 0x26b4192835d05c6 0x1eec4d64ae383d2 0x296435e4ae395c6 0x168c2f34cd18ebe)) (q (w 0x33562f3864299a7 0x335e16e8cab1781 0xc8c0808b35008e 0x336e00a89aa99b3) (w 0x2b0465a8b331341 0xae409b8139020a 0xb7c64581c699bb 0x152c6514cdf9972))))) (q (q (q (q (w 0x1c744d0895f133e 0x32ac66b8b3314ae 0x2a9c023812d022a 0x269c6628cd299c3) (w 0x2e1433b86790e36 0x11ac2968cd1027e 0x12c4d0899d09c6 0x32d44968a1f0092)) (q (w 0x2b5407a8ac1149e 0x1d1466e8ce10266 0x336c4d489af0c1a 0x32d615c87c30f5e) (w 0x1c942f386fd0f25 0x13cc20e8528998b 0x122c2cc859b07e2 0x1bbc38282da99a3))) (q (q (w 0xfa4522859899a7 0x1bdc59543e986fa 0x1e5a595c3f10b8e 0xfa452285c10dfa) (w 0x2882595cb2b06fa 0x2cac339847f0846 0xd0c1b0826f198a 0x1c6c1908bd305a6)) (q (w 0x91c66985c085a7 0x310c1a183e9037a 0x3344169835d06c6 0xd941ee42d38e36) (w 0x2cae61582d887d3 0xb7a621c46b07b9 0x22e2662c6ef0e0a 0x19d2668c71d0952)))) (q (q (q (w 0x1b5c2cd8ce38846 0x1244245808299cb 0xa5c1b0827919ca 0xd8c6558b2a99cf) (w 0x166c27985289657 0x33a633086c70b32 0x108c675c4190b35 0x171465c8ce90ce6)) (q (w 0x8c6458cc50b8e 0x1b6265cc71b0042 0x27a674c6290916 0x124406386d7084e) (w 0x9dc13c8ce90106 0x12674c29706c2 0x21c09e47d58faa 0x21e0ca815902ba))) (q (q (w 0x1b5a09ec55309c5 0x56614b836104f2 0x178a676c55b09c5 0x33be2d186130e52) (w 0x2eec678c06307b9 0x2694303872c99e7 0x1e543088cc699eb 0x1c6c1698893133a)) (q (w 0x105c294875719ea 0x152c2cc8595135e 0x226447c8a130a5a 0x127c25d888d121e) (w 0x14c02a89a112be 0x2b045278b3314ae 0x45407081050212 0xae409b8b350272))))))) (q (q (q (q (q (q (w 0x2cf439642d38eb6 0xd8414b8b850ece 0x2f4c55389af0686 0x2a9e59583030642) (w 0xa846538343135d 0x2f4c1ae8363066a 0x13cc294842302b2 0x16642cd89a90a5a)) (q (w 0x21cc1ee845708d6 0x24b4260888d121e 0x287c507899d1776 0x2a9c070810101ea) (w 0x223602d875b0966 0x4cc665804719bd 0x22344cf8ac10e3a 0xae40f489a50c0e))) (q (q (w 0x14b43cc488d85a6 0x224e08a88931946 0x224c4cf83811171 0xd0c041836104de) (w 0x183467089af1636 0x268406d8ce91352 0x335c599800d17a6 0x332c0238cd91972)) (q (w 0xb4c3ad81e90266 0xd72446c88d0e36 0x2a9e1818893866a 0x14b44d78c4f194e) (w 0x2f4a595c4e319da 0x32e61ae8361052e 0x18445958cbf1341 0x4b450f804b133a)))) (q (q (q (w 0x38407a8ac1149e 0xb4e15c82d3111a 0x26b2446ccb519b6 0x22364468ae30e2e) (w 0x2b8e306860713d5 0x283c4ff828b1279 0x2cae38889aa941f 0x339a65acacd1355)) (q (w 0x298c095800919d2 0xc84191832517a6 0xd8c1b08cb5008e 0x24e265acb2b0272) (w 0x27ec0388cc78516 0x11c08f8acd001a 0x298c52a896e9997 0x295619a8a0313ae))) (q (q (w 0x245c48c890b0ec5 0x26a433c8781122f 0x33664d78cd78e8a 0x295439d8721134e) (w 0xc845958ccb066a 0x32d41b083630606 0x223409c81e904fe 0x16ee2dd81c694ab)) (q (w 0xc841b0834314a9 0x2956446827f06c6 0x18cc4d08c891339 0x33644cf8741022a) (w 0x1cec38f8721134e 0x42416b89ab159a 0xd8c1818a5501c2 0x223413f8361066a))))) (q (q (q (q (w 0x26741ce83d494ab 0x189c31989a11776 0x9e46728457133e 0xc84192836117a6) (w 0x189c566810901c2 0x9fc1b182d70e82 0x7e44d58c55134e 0xd8c52a813305ae)) (q (w 0x331a0fcc88d04fe 0x269a1eac9fb15aa 0x1c7c3908a0f19ae 0xb5c0fc83d50e76) (w 0x2954099813701ea 0xd8419a83630606 0x17620fcc88d04fe 0x7e44d642d7873a))) (q (q (w 0x223413f8363064a 0xf563e089aa83f3 0xb4c66641f983f2 0x2b5449642d386c6) (w 0x26a44d78ce10516 0x1f0c3d78cdd135a 0x7e413f82d30f76 0xf6a0fcc88d03f6)) (q (w 0x11ac33c86bb0d72 0x1ae62cf85d485a7 0x1f7e47687df0e59 0xb7a446c3b707ed) (w 0x23ac47d48ed97c6 0x23ee2ad8a4a91d7 0x283e00480070255 0x31e2525cbe507b1)))) (q (q (q (w 0x19dc3cd4a558606 0x2cae2cf85d695ab 0x152c09f4be3873a 0x19e41ce8c74827f) (w 0x31565c8879297cb 0xb7c2668381038d 0x122c30e83f698eb 0x27ac145893498f3)) (q (w 0x331e5318360996b 0x132a665c8fd11a9 0x9bc5c84ccd8a1e 0xca418d822e99af) (w 0x32b61ca8cac99b3 0x336e114822d0665 0x31ba66ec5a30bb9 0x8c2664c6f893e))) (q (q (w 0x41c670c13919bf 0x339e37c86eb19cb 0x2082624c0631891 0x217c40248218e8a) (w 0x33a617289aa900b 0x9dc66c4ced9316 0x12340b280c919eb 0xd8c1b0862100fa)) (q (w 0x2c320b2c7c10e82 0x166c2cc80c908a2 0x262a67bc07d091a 0x1ff42664cf983f2) (w 0x1ffc1b289af135a 0x2e0437c871f05ce 0x246438788c50e76 0x2f8c0fa88d1133e)))))) (q (q (q (q (q (w 0x167c319899d073a 0x189c4d28a97134e 0x7e467687c10e82 0x1fa4387899e83eb) (w 0x7d44d08723159a 0x2a5c31989a7133a 0x9fc1b181f103f6 0x33b43e08741002a)) (q (w 0xc9c1a141f583f2 0x20844a289af05cf 0x304c38689a5185e 0x29223f4c30319da) (w 0x4cc48c80e11116 0x2f942ec811511a2 0x26bc4d38679073a 0x1fa439d871f0e42))) (q (q (w 0x12cc24f8165133a 0xd840f881fb03ee 0x24b43e0827f06c6 0x540fa89a90516) (w 0x1fa667c81f919da 0x143c61c85b70ee1 0x1d143c047fd8e1e 0x23f448e87fd135a)) (q (w 0x19e41ce85d911aa 0x1c844d789a70c7e 0x1cec4ce86f50e3e 0x1fa44cf870f19ee) (w 0x1d040f881fb03d2 0x1f0413f8361066a 0x7d44d4828b125a 0x33e40fc8ced002a)))) (q (q (q (w 0x231c193894483e3 0x232c4d788ef0686 0x2eec4ce85b51042 0x26945c2899f02ca) (w 0x2b34609870d0e1e 0xa2c49681f11342 0xd8c18181f51352 0x7dc0fd87c106c2)) (q (w 0x33b467c801504fe 0xedc63c401583f2 0x1e5434b8b9082cb 0x2dac43141f18f32) (w 0x7de1bb81f58802 0x26e20fcc6490c9e 0xd8a0fdc6110c1a 0x171a3f4c3210542))) (q (q (w 0x1ffe3b887fd8dfa 0xb8e19282e306b9 0x1e5e3cb86f50f31 0x28423ccc2b50255) (w 0x92c0e348218a96 0x114c2e448cb804e 0x23460148a268b93 0x2d1a027c04f1851)) (q (w 0x1ef455948d58e46 0x1dee080877a91df 0x2d4247ec06f1641 0x1c4c5f54a278e32) (w 0x2c8638c8bfa952f 0x2f8a45cc71d1171 0x1c4c3ff4b518bde 0x2dae1968c448fff))))) (q (q (q (q (w 0x2ac25f1c5eb1905 0x151c21b4ab18bd6 0x1b2e38886ca886f 0xb4a5f2c713187d) (w 0x1f4c00242d38bea 0x1f2e3e580048fa7 0x6a002c7d10009 0x209c113401b8fb2)) (q (w 0x1f6641482268fa3 0x99a113c82d044d 0x20d413348279066 0x20a641c82b084cf) (w 0xac2416c83b0561 0x212c17942b1907a 0x20ce43d840085e7 0x100241ac87d0801))) (q (q (w 0x220c20048399102 0x10fe442843e8803 0x13c241dc8a109e1 0x2294278483d9146) (w 0x212e45f85a089e3 0x168243dc8c30b41 0x22f42d0487d9182 0x1ba647986e88b43)) (q (w 0x10fa3a7c9090e9d 0x246441d443f9232 0x6e487801a9077 0x20f2179c90f05e5) (w 0x243c374483d921e 0x200e42f88028dd3 0x99a3f6c85f0fd9 0x24143e8426790be)))) (q (q (q (w 0x20ce48288328fa3 0x203a2d0c9050b41 0x241c3e5480f920e 0x1f6648387d88f97) (w 0x1fc241ac9071069 0x23d440847f191ea 0x206e47a881a9023 0x21aa42fc8f510c5)) (q (w 0x23d4425486391ea 0x204e47088129097 0x12435c8e110d9 0x2384113400591c2) (w 0x1fce45587f2844f 0x2192404c8ab1011 0x22ac44448659156 0x1f4e45587d290db))) (q (q (w 0x216a41cc8ab1071 0x21743f5485b90ba 0x205e42e88168fd7 0x1fd240fc85d103d) (w 0x217442a47f590ba 0x202e42e880a90ab 0x2daa158c85d0561 0x101451d485d8e2e)) (q (w 0x220e2fc8c8c9103 0x2f92365c62f0d95 0x69c61248858f46 0x1d9c32385c69113) (w 0x228e0d385b49143 0x22960d38ae1058d 0x320b2c06d02c9 0x181c4da48ab8706))))))))) (q (q (q (q (q (q (q (q (w 0xab442448bd8c22 0xb240d288bf855e 0x840e348c1859e 0x2292461c2df11da) (w 0x1dd2452caed1446 0x23ce33888e184a2 0x132c264841f0dfe 0x134628784d10e2a)) (q (w 0x23d610d82410391 0x24160db82b505bd 0x241e245863707ed 0x264a484c4111591) (w 0x1b4a487c98d073a 0x1f3a48cc61f0d1e 0x135c26d84a7073e 0x15242a188389477))) (q (q (w 0x265433c899295c3 0x27c41b589be96d7 0x26542ff899097cb 0x27c42ff89fe97d7) (w 0x26942ff89a897f7 0x26fc30289f09827 0x25a43028960984b 0x17fc30589b49853)) (q (w 0x2694302899c985f 0x271430289b09873 0x17b42ff89f2987f 0x23ce4798770988b) (w 0x29b463cc4ad0019 0x131c20f88f29907 0x1cb447586bc991b 0x335a475c60b08d6)))) (q (q (q (w 0xd942674cd78486 0x9ac13b80c299ef 0x33ee01582da99f3 0x8bc63bcc770566) (w 0xd8c1ae885d04d6 0x232c0b74cfd85c6 0x1b743af4cff85b2 0x34065118a2d0b62)) (q (w 0x340e25184a116bd 0x16ca682c46707b9 0x38437182d9033e 0x19c2683c4c1096e) (w 0x288c6834d09849a 0x108c6844d07951e 0x1dcc3ba82db1a13 0x13aa685c6f50df6))) (q (q (w 0x2be41644d0d8a5a 0x2b92687caed151e 0x2b963bb8775048e 0x2122688c72318a1) (w 0x1e52424c1cf03a2 0x1c5c67e4d138ea2 0x31dc16e4cfd864a 0xa541174c778566)) (q (w 0xcd41ac4d15853e 0x34662988b129a2f 0x346e22e84650801 0x139a68ec64b0d69) (w 0x14cc2c34d1f8dfe 0x159c2578b729a43 0x34544964b738ea6 0x20e446d865c9a47))))) (q (q (q (q (w 0x349e25084ba9a4b 0x14c468c8a7f0b0d 0x208e41188fe9a53 0x344a695c5310b0d) (w 0x89419f4d2d8e4e 0xd244af4225867a 0x108c338433d935e 0x286c25d433f8ee6)) (q (w 0x22c44578a8f14a2 0x15942044d2f8b0e 0x34ce2d388f09a63 0x34b269ac0a50325) (w 0x34de3d1856f0692 0xfc269cc421013d 0x108c3ba4d3b8762 0x34fe1d68a289a7b))) (q (q (w 0x344a6a0c5191555 0xd241af4d438f46 0x167c33c85d29a8b 0x3526232858c9a8f) (w 0x1ad26a5c3370f05 0x4a45574d4d8872 0x1f4442683128253 0x3402176c2ed109b)) (q (w 0xbb43af4aaf8c92 0xcd41af42ed8ece 0x1084014838e9a9f 0x354e2b684e29aa3) (w 0xc246aac7490ec5 0x3566393879a9aaf 0x1e02088c71d0221 0x2ab26adc25b04ba)))) (q (q (q (w 0xd0c6964d5d8f46 0x357e3dc8d5d0cce 0x358641988d90cb5 0x20da6b1c7ad1a89) (w 0x16d2146c28d0fa2 0x20cc44345b5802e 0x1382443c46f106f 0x196a6b2c7290766)) (q (w 0x1f544334d67846e 0x13926b4c01706ea 0x1e7c5ad4d6b8952 0x26bc6af89a89adb) (w 0x35be3cf8d2c9abf 0x1f5a6b8c2350ecd 0x175a6b9c65506e2 0x96435c4d758082))) (q (q (w 0x232447f4d7784ba 0x35e62cf87330b62 0x35d26bdc4390ba5 0x15bc4b84d75807e) (w 0xdd620683749afb 0x28126bfc40f1acd 0x1a3c36c4d7d9afa 0x360e2cf85ae9b03)) (q (w 0x10222dac1a90b69 0x357c27984230ad6 0x1c5c1928a6b155a 0x26a26afc9ad135e) (w 0x361e4d68d858f72 0x359c6c4c83111b9 0x1e8c3dc89fe9b17 0x27f43d68a049b1b)))))) (q (q (q (q (q (w 0x1a3c3cb4d8d9b1a 0x36461d985dc9b1f 0x257a6c9c4a9099d 0x10c43bf4d958ade) (w 0x1d826cbc53b0b16 0x1d826ccc657046a 0x36544d74d9b979e 0x367622c83da9b2b)) (q (w 0x366632b8b6d1b31 0x35c26cfc667038d 0x12a454e4d71846e 0x208e41182049b43) (w 0x368e4d482a91259 0x1e026d2c8df0d11 0x10742934da78e9a 0x199c5564da9899a))) (q (q (w 0x24ea196c717065a 0x285a6d5c9250a3a 0xd7a6d6c40d081e 0x1eb41a481f10542) (w 0x20e446d86589b5f 0x1b6a6d9c23f1b63 0x1d1c3b14db58c8e 0x3f44768c749b6f)) (q (w 0x31d6088871d056a 0x10226dcc4a1096d 0x7c26ddc51f0a16 0x31526dec7ad0686) (w 0x1eb415082970686 0x36fe63085ae98ab 0x315430e868f184d 0x35926e0c7ad0d1e)))) (q (q (q (w 0xecc1fb4d658952 0x11d424084089b87 0x133420e838e9b8b 0x2407e8dc78996) (w 0x372e3aa87729b93 0x14fc6e6c7451711 0x132c59184cc9b9f 0x14ec29888389647)) (q (w 0x14ec2988bd09ba3 0x375628c84089ba7 0x2bcc61a827917a5 0xa5c1174af395f6) (w 0xcb41a14dd78542 0x376638082de865b 0x2f526edc39509d5 0x1f5a6eecd070606))) (q (q (w 0x288c2d74ddf8c92 0x378e1d684089bc3 0x1af46f2cbd90b11 0x37a63a3875e9bcf) (w 0x37ae574839307e9 0x178c2ee827503c1 0x1a424783f69bdb 0xfdc01183ee9bdf)) (q (w 0x37ce1c983ee9be3 0x37d62c38a910975 0x2d6a67dccfb05b9 0xfc2593cd2d164e) (w 0x120c1f84d2d808e 0x32039c07306fe 0x29fc3bf437f8962 0x1d143bf4a7f8b0e))))) (q (q (q (q (w 0x37e604a816e9bef 0x19963328519148d 0xb6a6fdc0ab018d 0x1bec3b98cfb1b3e) (w 0x11143534dfd8dea 0x2ece3a18bb29bff 0x35ea700c5ab096d 0x19542d74d7b8732)) (q (w 0x107c1c74e0386d2 0x381e02183a69c0b 0x19641bb886511b5 0x12ec11f80171c13) (w 0x19541b88a169c17 0x174a706ca2d151e 0x162a707c431085a 0x15942704e118a7a))) (q (q (w 0x1e6c33b85d49c27 0x2c443b187430dba 0x1cb447c88f7145a 0x313636f8c4c9c2b) (w 0x385e4598b030e59 0x176c2ef4e198b0e 0x176e38f877d0bba 0x53a70dc44b0781)) (q (w 0x10142924e1d81b2 0x22dc48045258a56 0x1d0270fc5870a57 0x27a710c6330f7e) (w 0x7606380c9003a 0x388e03e809f0195 0x296a712c4730b31 0x2e2713c6790e8a)))) (q (q (q (w 0x2e60c7818d04ee 0x1f7633c87450fb9 0x2a7a714c5030811 0x1e9c58c4a9f8f66) (w 0x10940b1809e8f4f 0x3140648245004a 0x91638784cc82c7 0x2c7e3248745163d)) (q (w 0x4e2715c06d0019 0x31aa716c077020a 0x31ae3d783430642 0x1eec171c71705c5) (w 0x38c62fc872c9c5f 0x1322719c52d09a9 0x197c3b84e358a1e 0x44c00580829c6f))) (q (q (w 0x28e409981371c73 0x38f647c872c9c77 0x327e36e86e3193d 0x244c25f86df0ec9) (w 0x16bc46688c915fa 0x12fe57e84be919b 0x38fe392868f18a9 0x1564720c04b0781)) (q (w 0x2b22721c4e509ce 0x12142044e458ca2 0x33260248cc89c8f 0x1022724c70d0f4d) (w 0x1ea458c4e4b8a1a 0x161c53e84d69633 0x3936295858a94fb 0x17fc4c14e4f8e5a))))))) (q (q (q (q (q (q (w 0x1b0c6ae4e5192fe 0x2fcc34b8cd906b6 0x14fc3a28c108d87 0x28443a289169823) (w 0x2fca729c30f122f 0x182c3964e558f46 0x182c2338e4e9caf 0x396e03881389cb3)) (q (w 0x2ac0c54e5d81fe 0x1c2c3da873a9cbf 0x398e3168a3e9cc3 0x139c27284490781) (w 0x4da732c7230962 0x39a60338e678242 0x39ae33d83990ba5 0x1632736c6790f09))) (q (q (w 0xd725ecc6bb17b2 0x39c63f48e6f8686 0x19c739c125026d 0x25e42fc89809ceb) (w 0x37f66fe8d0a9cef 0x4e22ddc02f0b75 0x4e273cc133008e 0x1eb456d4e7b8046)) (q (w 0x1f1c43083769cfb 0x3a0647681c69cff 0x1d345644e8385be 0x1e143c184350d02) (w 0x3a165158a5109aa 0x281a743c71d05b9 0x6f42e04c7f98fe 0x182c4c14e898cc6)))) (q (q (q (w 0x3a3639087389d17 0x1cfe2ee873f0bbd 0x3a3e5038a71173d 0x1ce2748c5a30b81) (w 0x12a42734e938c4e 0x3a4e3d88e929d2b 0x1b0a74bc44f0d49 0x115c36b46c3865a)) (q (w 0x2e5a74dc6471d33 0x29aa74ec3191a2a 0x1ada74fc32b0a3a 0xcc42c34ea184fe) (w 0x18542d1873e8663 0x19fc3bf4ea38e42 0x3a9e364835a9d4b 0xe5c21bc437087d))) (q (q (w 0x10fe5288a2b0cfe 0x1ad2541ca830ba5 0x239e33c8c4b11ce 0x31c274ece9d15f5) (w 0xd241ae879704de 0x23b42dd4ea9972e 0x23b61b58af48b77 0x1e52755cd1506b1)) (q (w 0xe042634ead8f52 0x28ac5888c329d5f 0x21c643883da9867 0x12f2758c48b0db5) (w 0xdac2604eb382b6 0x167c2f585b09d6b 0x1d1453487809d6f 0x3ae6245859894d3))))) (q (q (q (q (w 0x2baa582cb050e61 0x3aee1b1835d05f2 0x132a75ec7c10b29 0x1c3c75fc4c7005a) (w 0x3b0e03a8b4c9d83 0xb6416e82b517f9 0x3b1e0cc8b989d8b 0x1c9434d83af0bb9)) (q (w 0x3b260db82d8875f 0x3b2e392868f0f21 0x28f2766c4a91499 0x111c0c94097812e) (w 0x1c6c4824a3d8b32 0xbdc191814c920b 0x3b3e39484e685ef 0x1dda768c24d0385))) (q (q (w 0xa9459d4ed38656 0x3b5e04081349dab 0x1dd254ec7291539 0x3aec16c4ed98656) (w 0x3b6e2de84ce9d77 0x1e5a76ec3810999 0x1de276fc6950ae2 0x37ca770c7150a3a)) (q (w 0xca43b94df39be2 0x3b8e33687130ea2 0x233a666c7151999 0x11ec2cc4c219842) (w 0x139422484e69dcb 0x3ba639184e49dcf 0x3bae265841d0999 0x28a26d4cda90995)))) (q (q (q (w 0x1c4416e4eed8772 0x3bc628684c89ddf 0x3bce270805509c9 0x102277ac7230952) (w 0x139c2718443095e 0x14c39183f715d2 0x14c2734ef78092 0x3bee035821c9df3)) (q (w 0x350276ec7191db9 0x3bf62548d418e2a 0x303e38a8103181d 0x298c1ac4eff8952) (w 0x3c0e22b85829e03 0x38da782c3b707e9 0x33ac3bb4e378e26 0x3c263dd85949e0f))) (q (q (w 0xfc22c9c47f0b25 0x1322785c47f06fa 0x3c3e0848f0d8702 0x3d415a84b101bd) (w 0x2c242044f11823e 0x12b42654b0989d2 0x85c13883609e27 0x372e32f8dca9e2b)) (q (w 0x2c2278bc26b0dad 0x1b409283b51e16 0x3c662568edc9e17 0xd8a78dc5a30b89) (w 0x1c4c6604f1d8546 0x3a7e38a8e9e9e3f 0x106426386ff0ee1 0xfc2790c715082a)))))) (q (q (q (q (q (w 0x158c2cc4f2380ee 0x3c9612886728ac7 0x2a72793c4af1de5 0x3bdc2f14f298962) (w 0x18841d987231bda 0x122404a80ca9bdb 0x3bde23a86d88913 0x1902795c6990da5)) (q (w 0x110c1f84f2d83d2 0x3cbe09284e300da 0x3cc60cb85390b0d 0x12da799c10102d5) (w 0x42456e4f35965a 0x3a4e3868e9295bb 0x16fa79bc4af09c9 0x1bc438185c51da2))) (q (q (w 0x3ce624583f89da3 0x4da78cc0f71e31 0x23e43994f3b80da 0x3cfe63284d89e7b) (w 0x1dc27a0c7b71585 0x1c4c3a8865f0f3e 0x1c2c3ce873a9e87 0x1c2c3d887388f3b)) (q (w 0x143c38a84c69e8b 0x143c3d08a469e8f 0x42438e82de9e93 0x8c01681349e97) (w 0x3d3e20285789e9b 0x1c6c0db80f505bd 0x3d4e04081369ea3 0x3d561728a231e79)))) (q (q (q (w 0xe4a7abc24b0385 0x3d661f78df1083e 0x138c27283bd06fd 0x9bc353437f8e52) (w 0x6dc15982da9eb7 0x2ade1478ab69ebb 0x3d7e0ed82930439 0x3d86390870b0e79)) (q (w 0x3cfe24f8f3f0e61 0x3d8e01684c50725 0xf627b2c7250bb9 0x7be5a8839d03de) (w 0x28ca6d0c7291b41 0xbc0e14a338e8a 0x175c13181d49ecf 0x1d1453f4f698ba6))) (q (q (w 0x39ae2fa8e6a9ed7 0x3db619587b90eed 0x3dbe07380ef0fa9 0x10227b8c2f90299) (w 0x27ca7b9c47308fe 0x8ba7bac5f90c16 0x7c10a4f7785ea 0x22fc1644f798056)) (q (w 0x1c9c2578e12917f 0x3dee09081309c27 0x13327b8cf710319 0x3df637c86eb01ee) (w 0x1d147bfc30f0ec5 0x3e0e18687629f03 0x11a47c2c1990b15 0x27cc1d98c569f0f))))) (q (q (q (q (w 0x17a40fd8ae30bf6 0x1bf4195877298af 0x14345554f898dde 0x3e2e11d87669557) (w 0x1a9613d84530d49 0x2bb41868f8b058d 0x10b41d44f8b945a 0x3e3e29f85869f1b)) (q (w 0x32727c8c6490b61 0x237a7c9c79b0a5a 0x2a8c26b4f9590c6 0x3e5e38382de9547) (w 0x3e6628986710ee5 0x3e6e347872517e5 0x36423fdc7fb1a35 0x10441e94d918b46))) (q (q (w 0x3e7e3888acc9f3b 0x3e8633b852d0f2d 0x13aa7d1c41f0719 0x1dfa7d2c79b0dfe) (w 0x2e827d3c7450a6e 0x377471e4fa98f52 0x226a71ec36b0c0a 0x12b463a4fab8212)) (q (w 0x1eb43478bae98eb 0x1c6c18b8f5c975f 0x3ebe1e385829f5b 0x1fa45e98343191d) (w 0x1ac0974c8f9ce2 0x3ec633b86b49ce3 0x1cba77bc6951ded 0x216c2004fb38c1a)))) (q (q (q (w 0x2c061818b009f6b 0x3ede21382530ce1 0x166a7dcc5170ee9 0x1bbc2ed4fbb8886) (w 0x1e9430d868f0e72 0x3ef603a81388bb7 0xe32794c11f1e51 0x144c7834fbf805e)) (q (w 0x2bbe1958aee9e0f 0x5bc26487191aa1 0x19dc5df4d518996 0x3d8e20e8f62977f) (w 0x3ba26bfc6b31afd 0x1e8c7714ee98952 0x3e6e3cf8f9a9dc7 0x2b723cec71f0f39))) (q (q (w 0x1c7c7d44add8e3a 0x176e39285da9f53 0x2caa577c7b915dd 0x17b435c4b2b8bda) (w 0x1cfe390873e9f83 0x3aba640c7211901 0x105c7904fc38e32 0x3ab638f8eac9e43)) (q (w 0x33ea6e5c7131b95 0x187c7af4fc58e22 0x3cce1918f329ebf 0x3d727b0c6211ec1) (w 0x141c4404f5d8e36 0x351e2f58d469103 0x37226bcc5ed1af1 0x2c7324dc98e3a)))))))) (q (q (q (q (q (q (q (w 0x315e3068c569ccb 0x357a685c6eb1a15 0x1c946e04d5f9b0e 0x3f1e23c8e469b83) (w 0x37f2593c727164d 0xb473d4dfd8dd6 0x323e3d68c8e9cf7 0x3c52196c7ad0659)) (q (w 0x8cc6cc4f15851e 0x10fe2a3843e9b33 0x1262361c7ad0d85 0x15ea24cc49b0806) (w 0x179224dc577080e 0x3d422bbc5e10dee 0x12b46e4457b856a 0x10fe22d843e8bc3))) (q (q (w 0x37aa2f2c7170d85 0x27a2361c3f5005a 0x16ca6e4c5fb0c0e 0x39da7a8c59f034e) (w 0x3d547a84e77996e 0x2a3c5cf4f558bda 0xb9439988f91f93 0x3edc0b74fcb8c0a)) (q (w 0x1a2a7e6c7771f6f 0x3f3e46f882b0c9a 0xc0c25d8af1059d 0x18d47a24af18ee6) (w 0x7be0f785b29e8b 0x224458888771192 0x167c24f8b9f1116 0x3f4e20f87769fa3)))) (q (q (q (w 0x1bec45c85bb1e95 0x16ee084873b0df2 0x2f227dfc41d1f7d 0x325e4c6e10dce) (w 0xe742e94fd580d6 0x32ca7ecc59f1faf 0x14442cd4cb38dc6 0x26227edc7c30916)) (q (w 0x14ac2c64fdd8c0e 0x1c0894fdf8e5a 0x229c2a74fe18016 0x13627f2c8351fc7) (w 0x12bc2754fe7873a 0x19e435b4fe98e4e 0x3fb673f84b69fd7 0x28b45478bbd096d))) (q (q (w 0x1f1c3f780f09fdf 0x3fc611981ae8fdf 0x4ca7f9c1051cb5 0x1cca7fac11f01ea) (w 0x3d2a632ca1318ca 0x3a06084871d1d02 0x3f7a7fbc1091f79 0x2adc1b04ff988d2)) (q (w 0x15c42b484089ff7 0x3ffe0cb8e589ffb 0x400629f853913b5 0x40044b2853712e5) (w 0x400618b8ab692cb 0x30bc4f586051371 0x40160cb8e18a007 0x1e6a803cefb0019))))) (q (q (q (q (w 0x2adc1b150098d3a 0x141c6ea500b8566 0x403e0ec8214a01b 0x325b6cb6d03d9) (w 0x295c0975011823a 0x40561088138a027 0x3fdc80350178212 0x40661068138a00f)) (q (w 0x87480380810bc1 0x401e0849019036e 0x405c80382090271 0x2adc807822ea00f) (w 0xc5c15a800d00d6 0x1c7416c82df0642 0x327fbcff70212 0x401c7fb500f9cf2))) (q (q (w 0x66c49f4ff78212 0x6644925007924e 0x26e2803d007032e 0x165280bc46d08d2) (w 0x98c35d4fbb9f76 0x1b7c752501984b2 0x406e51188889d4b 0x1ad435d82371a49)) (q (w 0x311e6238730a03b 0x5ac13b824f1eed 0x3dde0c7818d02d2 0x3f607e89050bc1) (w 0x1786023804b09c5 0x2b22533ca670e5d 0x16cc2d884110c9a 0x1ca41d98c68a03f)))) (q (q (q (w 0x1d2c2a0877ea043 0x409643783a8a047 0x409e00a8f5312ed 0x40a62a085471591) (w 0x40ae243847b0811 0x40b6479866d0ee1 0x23e2817c60b0e69 0x13cc2ba50318fae)) (q (w 0x40d639089a6a067 0x17b44d350378e7a 0x13cc2bc5039934a 0x364630b8d90a077) (w 0x35d43e9881d03a9 0xe842eb503d819e 0x18e4040821ea07f 0x16c4208865aa083))) (q (q (w 0x196e0d3859f1ea2 0x410e12682410da9 0x26ba822c7c70fcd 0x412639c90478e3e) (w 0x756415881b03a9 0x34ba825c4670d75 0x1ac09b4d2f8a6e 0x23b62cf88eca09b)) (q (w 0x7da827cc7106c5 0x197c36d505188ce 0x10747e950538916 0x41560d382ca9fa7) (w 0x85a82bcacb1ca9 0x15da82cc21d0042 0x13ec0a6505b9786 0x23c06140dd81ba)))))) (q (q (q (q (q (w 0xd7a27dc0711a2a 0x170a82ec251048e 0x1a142ec505f837e 0x3dbc425839f03a6) (w 0x74e564840117a2 0x41862a3839709a9 0xe741cf8f6f10f5 0x1fde3e587f6a0c7)) (q (w 0x2f42832c0cf0fdd 0x300a833c5350a5e 0x300e5168aed01da 0x394834c36716bd) (w 0x127c52484b701d6 0xe32835c39f072e 0x41c264506d9cf6 0x2a3c5d6506f8706))) (q (q (w 0x2eb648188f90fc6 0x1cca838c1e10bcd 0x12c1df4cb19962 0x41d630985dea0e7) (w 0xb7476287071171 0x41de38e81091cf2 0x41e65e888630751 0x41ee09b80d50271)) (q (w 0x233618786491199 0x2c7a51ac7451469 0x66c7ef4b1f8cf2 0x41fe3918e62a0fb) (w 0x1e4a840c62d0e81 0x351a841c7a90e3e 0xc1c58b5085872a 0x308661085b0a10f)))) (q (q (q (w 0x4e2740c1111d01 0xe741e95089820e 0x42363928792a117 0x16fa812c7d52049) (w 0x4ba847c5c11ece 0x1c9472a509181fe 0x425600a8976a127 0x4d2029c0531909)) (q (w 0x32642c11f01ee 0x4c206bc02d01ae 0x12a475f50979692 0x133a84cc50f0e2a) (w 0x1541e14ca99952 0x8e411f85b0a137 0x427e091812ea13b 0x212258fc5eb163d))) (q (q (w 0x21ba850c2ad055e 0xdac7a850a38faa 0x31fe1ce8c7ea14b 0x138a822d04500c9) (w 0x1bec16d50a78246 0x390409850a98dd6 0x15c77c50ab89ce 0x28ac5888c7e9df3)) (q (w 0x42b62fe8fd098ff 0xb3a857c7450ec1 0x1b8c7eb50b1833e 0x2d5466590b3940e) (w 0x42d629b8fa7123a 0x119c85bc5370b05 0x42ee0818132a173 0x192e326864b1591))))) (q (q (q (q (w 0x1d7c85ecba3173d 0x2d5e5ab8c4aa17f 0x43060918a3906fd 0x24743718ccb1fad) (w 0xe7433c8c4b16ae 0x43160338136a187 0xf02863c1a7058d 0x69c7c850c980a2)) (q (w 0xac0e14f918b3e 0x433615682c6a197 0x433e29d86830efd 0x16ca238c83708e1) (w 0x2caa0d4c1a906e6 0x13520e8c1d1074a 0x80a41bc42d1d4a 0xc1c3b050d184be))) (q (q (w 0x1a0441550d38e92 0x435e3a28c4aa1ab 0x1ad286cca671421 0x346c86dc6bb046e) (w 0x2c1e1b28b06a1bb 0x1d7a179c2ad05e5 0x23e451690df8c9e 0x438e24f8feea1c3)) (q (w 0x5ba872c0230991 0x124436b50e78052 0x43a636e85d48923 0xf6a875c6791896) (w 0x40c44d50ed80c6 0x43c603a9090a1df 0x1752879c07d0191 0x4d287ac25f04ca)))) (q (q (q (w 0x119c2c150f7820e 0x2a2e1b58a8aa1f3 0x1f3a87dc0510319 0x10c10150fd81de) (w 0x1aea87fc3a90072 0x4192880c439085e 0x319426a91038082 0x1ccc47b8a2b093e)) (q (w 0x441e21984d8a20b 0x44266d6864f0d79 0x1ae459584350d15 0x23946b38d7903d6) (w 0x37da345cd7711ba 0x151c26a88e5886a 0x1a3c3928b5a9657 0x442e3a38c469acf))) (q (q (w 0x26ba886c371096d 0x9640eb510f94d6 0x802888c201040a 0x8840eb51138086) (w 0x44447f881af0406 0x445e3d789a2a22b 0x1f4c40c88152229 0x3ec43cd51198f96)) (q (w 0x8047f882029f63 0xa0c6b882eca237 0xf2473f511d8d7a 0x50c0c5511f8026) (w 0xc541138850a243 0x20b63e9882c90a3 0x7c66d7832703e1 0x151c3a290e30801))))))) (q (q (q (q (q (q (w 0x7ac35c4daf8a82 0x4041918cfe83d7 0x203440f911499ff 0x2d7a43dc5a110f6) (w 0xd8a891c36d072e 0x2b6a892c3250f76 0x449450289710f5e 0xe8c0e78ac8a24f)) (q (w 0x1dd4567835ca253 0x10b421a86b4a257 0x44be00a89a2a25b 0x20aa898ce2f1345) (w 0x45409951338502 0x32fc0708c65226b 0x1d346a55137a25e 0x10d43a584009a97))) (q (q (w 0x81289cc7850f06 0x35fc102513b846e 0x5c1b591189aff 0x122c31483eea27b) (w 0x44fe24f8cb087df 0x450647c8a8f1491 0x44428a1c32b1289 0x1fda8a2c3c9073a)) (q (w 0x33c2c380eb032e 0x452600b84b6a28f 0x23e45479147220a 0x13540208901116e) (w 0x127c39688f71456 0x441689b8cbf1946 0x452e3a682e90f05 0x160c0bb840d2271)))) (q (q (q (w 0x3dbc3fb84b70b0e 0x2a3c89f80ef01ce 0x294448088b711f2 0x23dc51584d50082) (w 0x4414651849f0e5a 0x45243f75105a26e 0xb9465f9147019e 0x22dc26a8041220a)) (q (w 0x23dc4808a8f1456 0x44dc3968ca311f2 0x168c7b25105893e 0x21f289cc6130d1e) (w 0xb9489f487d9072 0xa24141882aa27f 0xa1e1439132a293 0x44ce4ee8517129d))) (q (q (w 0x45364d98517128d 0xa1c12c90450401 0x43328a7c7cf1056 0xf2489e50cd860e) (w 0x44c44c5513d873a 0x454e0709151935a 0x45563a483090ec9 0x455e424914f03f9)) (q (w 0x8d447885d103f9 0x455c18683150e9e 0x1d9a18ac7cf109e 0x3fb425b85d18822) (w 0x22dc7d784b68e9f 0x135447c8a8f1202 0xb9439988f71456 0x10342c1484f893e))))) (q (q (q (q (w 0x12dc06780ef1cfe 0x2a3c48088b70976 0x28ac26a804111f2 0x319424f873311ee) (w 0x213e89b884f05ca 0x12dc26a80172205 0x23e447b8a8f1456 0x3ebe24f872d1946)) (q (w 0x22dc26a8041228d 0x328c47b89011456 0x3ebe7d7849f0e5a 0x213e89b884f197e) (w 0x1a2e102868b2221 0x10241a186950f25 0x450c57787730dd6 0x26b43a889451352))) (q (q (w 0x13b43238231135e 0x3e342008d790cb6 0x41140cc8585085a 0x209417287f70d16) (w 0x206446e886f034e 0x44146c680410f96 0x2dfc48088b71622 0x12ec07780e71ede)) (q (w 0x28ac26a8c650082 0x2e7c511890311ee 0x2a3c89b84b706e2 0x127c172873311f2) (w 0x35fc6bc465b909e 0x160c2368f8d208a 0x22dc0d38b9f0cb6 0x21bc07380ef1202)))) (q (q (q (w 0x2a3c25d8f6f11ba 0x213c481882511f2 0x28ac26a8041226e 0x319424f873311ee) (w 0xc1c885465b85ca 0x10b47c691570802 0x34045cf85830cae 0x39c437865b1c1a)) (q (w 0x10425d80ef1ede 0x2a3c51588b709aa 0x23e447b8901104a 0x69c3998c651206) (w 0x213c89b849f05ca 0x32fc7d791368cb7 0x1e7c4f0465b8cb6 0x42c43ff468b8f42))) (q (q (w 0x1e8632f8ac30606 0x1ffe1b3839f2245 0x100426c81191edd 0x39c24f83670ffe) (w 0x31962a48543109f 0x35fe4ce8eb91345 0x1364706c0392225 0x150c2008f6f0232)) (q (w 0x35fa7d7c49f0a92 0x12da6bfc52d06d6 0x35fc4d450b1951e 0x1a2e24f868b2162) (w 0x1f3c0e88d67134d 0x1e7c858837120ce 0x23dc588852d093e 0x26a4172873311f2)))))) (q (q (q (q (q (w 0xb9439988f90d16 0x802345c0e701de 0x383426c803f006a 0x35fe23c84089acf) (w 0x453471b85970ea6 0x268c3db8eb9136a 0x10022cbc40b06ce 0x450c5564e0da21a)) (q (w 0x26944d787130cbe 0x26a46c689ad01da 0x450c56151039492 0x35d44a85105934a) (w 0x171c2ce85a31f12 0x3dbc26c8d67033e 0x197c20081f70ffe 0x127c88291330e26))) (q (q (w 0xd9407380ef01da 0x127c3dc84b70b2e 0x12ec4d689a901da 0x440c29b85410a8e) (w 0x2c44515852d093e 0x26bc34589ac8b2f 0x23dc41285970976 0x240c47c8a8f0cb6)) (q (w 0x1a2e24f82e50e66 0x1a2c2a085471c19 0x69c6b384bb1ede 0x209432d849f0b2e) (w 0x28ac47c8a8f1206 0x165e172873311ee 0x3d5a345c4110d79 0x3d5e2e38e0d804e)))) (q (q (q (w 0x1a2e68d868b0801 0x1d444d287130ee9 0x1e8c3dd89e69a37 0x251428b8d1a9f13) (w 0x3e244d189af2286 0x346e52480ed135a 0x3a827c4c7a3135d 0x450c6ae835f0c8e)) (q (w 0x1e8c19e87970cee 0x14b44d789a50e26 0x346c29c8b7f135a 0x23e4547865b093e) (w 0xb9439988ff17ae 0xc2c1674d1b8b2e 0x145c7844ea18342 0x14dc29689a3128a))) (q (q (w 0x346c32d913f01da 0xabc3ea4d1b935a 0x44161569156a207 0x35e427788f10c9a) (w 0x10cc81284010b3e 0xdc47d787f709b2 0x3dbc07380ef06d6 0x359c47c8a8f1492)) (q (w 0x209447b8a2b034e 0x127c17287331206 0x127c2cb8d1b096e 0x1ccc47c8a8f0cb6) (w 0x1a3c846459785ca 0x1fdc8a284d89a37 0x1d942088faf1cfe 0x1f2c40c82bd0dc2))))) (q (q (q (q (w 0x3bc24f82bf1ace 0x240c41284b701ce 0x2a3c47b8a2b145a 0x127c172873311f2) (w 0x13bc47842bfa27e 0x1fdc26c87ff20c6 0x39c0778a2b18ca 0x1a3c83a4765893e)) (q (w 0x1d9a831c7250b46 0x5e40605075858a 0x7f403284d904c2 0x455c8a791110752) (w 0xb1c183830d162e 0x1f4c172854f20ea 0x1f2c40c87c70fce 0xc1c18a902480cb))) (q (q (w 0x1fdc3a784d9058a 0x104420980650a72 0xddc1fd83fd081a 0x21bc4568daf0eca) (w 0x1f8c4128f6f10ce 0x28ac51689030fda 0x3bc47c8a8f16fe 0x1ccc47b82bf01ce)) (q (w 0x19689f849f05ca 0x7dc41a8c651fc5 0x19643b3426181de 0x236c47887492292) (w 0x2184432885f0b42 0xf6c10185d906ee 0x10e426c8035007e 0x2c441308433085e)))) (q (q (q (w 0x359c16281a101de 0x442c2e8849f1456 0x23e44808b93145a 0x28ac6b382c5189e) (w 0xafc0328903104a 0x44fc24f873311ee 0x98632d82e50b2e 0x17c46d8bc50cb1)) (q (w 0x10440fb8839073e 0x98429a852f0ece 0x1946b381a1058a 0x23e45168903104a) (w 0x3bc4808b931456 0x23dc32d8597227e 0x19624f82e50e66 0x10cc2a4811b09b1))) (q (q (w 0x3dbc00284010ff2 0x98607380ef093e 0x23e45478065096d 0x19624f82e50e66) (w 0x35e447886572209 0x13bc26c90250b3e 0x9843fb8b9f07fe 0x292407780e71f5e)) (q (w 0x1940d38d731ace 0x240c412865b093e 0x23dc51588f9151e 0x1962cb82e50e66) (w 0x13647f383c92229 0xddc432881484c3 0xd401f83db2236 0x4219842f09b2)))))))))) (q (q (q (q (q (w 0x446c01f84d8857f 0x7dc40a839f00be 0xc5600082bf1072 0xffe2a1854916be) (w 0x33c40a881d04c1 0x2b8418a81f704c3 0x150c2a4801707fe 0x1fdc89e84d887ff)) (q (w 0x9842cbc017093e 0x5c1b383151072 0x98600b81f7093e 0x454a18ac6fd0b7d) (w 0xd723a7ccbf00ca 0x26bc19e83250f46 0x26b429b85391316 0x1d3e032865b0e9e))) (q (q (w 0x40923b2c6130b7d 0xd723f3c0170ffe 0x19b40e147f998d6 0x1d962d1876490df) (w 0x2652456cc8f1351 0xcf41ae88ad0f5a 0xc0c29b8539135e 0x16343b38157223a)) (q (w 0x196c032840d0822 0x240445b88f9145a 0x2b8639688ff17ae 0x35c411e80a3017d) (w 0x6ba051c3130442 0x35c432c40bf8476 0x406432c41af8516 0x6bc0ff81d70442)))) (q (q (q (w 0x6740518767017e 0xf1c1e487490b1a 0x39406884d911e2 0x19424f87d5019e) (w 0x240c3f688250a72 0x240445b88f71456 0x5c0fb88ff17ae 0x215440f88170fd6)) (q (w 0x419c42584011016 0x28b4570883911b6 0x14bc3a7872d11f2 0x26a2051c65b0a6a) (w 0x44d426c41af8f5a 0x7dc051839f0443 0x1cb447b8a2b15c2 0x38424f80170e9e))) (q (q (w 0x3cd432d852f0a6a 0xbac41440a3893e 0x203440985a111e2 0x13bc6f4910b017e) (w 0x23e4516874f04c2 0xafc6b38003002e 0x23dc51589011726 0x1943998903104a)) (q (w 0x21ea05fc49f0cb6 0x34426c88f10792 0x19424f8597019e 0x23dc5158903104a) (w 0x23c211ec0170e66 0xddc06888610b42 0x984277823d1fda 0x2094032865b093e))))) (q (q (w 0x28ac47c8a8f1206 0x1ccc4808b9311ee 0x1fda11ec0bf002e 0x8f488382bf819e) (w 0x5c515865b017e 0x2fe24f873311ee 0x136401f80352235 0xfe6b38ff121fe)) (q (w 0xfc15f83a909b1 0x229c454880f10d6 0xd9c2088b7d0a9e 0x127c05f83fb07fa) (w 0x20943a780650cb6 0x28ac47c8a2d1206 0xfe00b873311ee 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(10,15099961385),(13,126033025614159698469126149),(14,62871669684270893469147278),(31,1349336658925427235392539081524754889562112021),(39,113260906135695),(41,1368199),(50,4464580488033418518569),(57,923348437818286213),(67,5760397469055007308873330329813009),(69,140753663131807),(75,544759511306613043529272934533),(81,2454429084401321666279580604112917),(92,67102983763327300746215558),(102,3481959),(107,108312298430598),(110,116010960257179),(124,1098981675319402643),(126,959376683940782227),(133,846776247090651269),(136,959382182841196677),(148,999917328266420359),(158,1013430327111630998),(159,2576175538829796645141711352627231),(172,1153054011597389999),(173,12581165904211053658180),(177,8154397711225463095432),(178,1085494518890438791),(212,107598235323386772274356229),(215,17249067120),(232,108203325431501441642864647),(233,2194628656703294464478074599187154229396646857850482950165),(234,2140029502325107515398),(245,886398317425758372751909134373),(246,14020088513050473963580),(247,487343506729484181095382454188539709521961),(248,633902378211998707192077475997),(250,178676679950412),(251,30226466255621554296102916),(252,309519165997544756919897989124),(253,1080973869852729385),(272,1540312442260308038),(274,174830805049374),(275,220455974060076),(290,1121513419298078868),(304,140707112580469322814415815666153968610857205819563307638565617685),(307,130870278536229392593764366),(323,1783457341564592145),(326,4132331908230449299472),(344,1842004136921817106),(351,135120634614169604),(361,314470925933248783541657018376),(363,108202919607636519171989542),(364,103366241058964),(369,140754468380820),(371,140200551882909),(374,114852565035825549130694684),(377,126035017979635242799374362),(379,981888634763567250),(382,9076897086833086128283),(383,314474552673922235021151223861),(394,9261364533069216522436),(399,139100905914525),(406,1148557009375191221),(408,4686022487209387999264),(414,12818825246),(415,5192923331761572848961158693486764),(417,17114325164),(442,11953868506667541897220),(447,1040453574142902404),(471,9408884439714182586569),(490,17248821368),(500,12101951378660031799304),(503,8892362091551220351172),(511,2096699365682442826247450881927231185112218156605624279061),(512,224306412503116),(539,68629144009654251201440942259461283910),(542,1121531563521679529),(543,15237582624165011775561),(568,33853465129440271045066768),(580,8892253978219175354504),(584,77380144857966263972266129),(588,1080987069898621072),(589,1144037465621446814),(604,1544781406935744532),(607,1932090974889607188),(612,120960574849172),(616,77380587588826834210037908),(625,122060220711062),(628,1013428127551529110),(632,15495814512753716641818),(637,837764648178663557),(658,1135030266232471708),(661,3088737),(680,38084668604606074516504606),(689,1153061707440586911),(699,1071984270166769830),(701,125906229469331),(713,1013431976714674377),(730,107598382910851807147368453),(732,5192923331761572817436508843057330),(733,77380440032891391016607912),(737,1062977070777794724),(740,131401304367238),(744,1711436583045472316),(749,140204444623079),(752,122060220211335),(754,1148557009711145141),(805,34156176249234388490338350),(813,4464580491881843695657),(818,9445881522748665798861),(837,8276134276314787336632057165553712),(850,131957436235919),(860,13208364209916567396390),(865,70126110207819738898407560),(869,636377351706831180215142916232),(884,1878068121400131634),(900,14020088513050473570349),(927,9187550532977523703905),(928,17181909224),(935,4575337523015324442665),(946,9003096605238333579460),(955,1153060608667254972),(957,134152566751389),(963,1153054010859307215),(971,1153061708313116862),(972,7896021713497137275014),(974,17114833145),(976,51180470761048302043058988256749592596),(979,140204444647649),(995,213856219611140),(996,8191210140077953040531),(997,216055242866692),(998,140754200477748),(999,218254266122244),(1000,213858904293420),(1001,222652312633348),(1002,224851335888900),(1003,15385071003414905397316),(1004,216057927548972),(1005,15385147540416294723604),(1006,314474553079800153585719427120),(1007,24764162152),(1008,1391681010038964244),(1009,3547445),(1010,38386973832971928157290518),(1011,16949482578549265417196542980394205190),(1012,140753663074477),(1014,3547409),(1015,1918587496001439842308),(1016,3252501),(1017,3318037),(1018,3350805),(1019,135120634412843012),(1020,9445881507351945978004),(1021,1256566424953634897),(1022,9261364533069014925476),(1023,27204041057644087159070738),(1024,3514653),(1025,3547421),(1026,3547423),(1028,3318049),(1029,3350817),(1032,3252517),(1037,3252519),(1040,14093884498192089202719),(1041,113945095673674101466365960),(1042,3547433),(1043,126941269622481847775969294),(1045,217707194990636),(1046,2140056527769685770244),(1047,1153054010859249871),(1048,224854020571180),(1049,213861052039244),(1050,216060075294796),(1051,945889557857589533980372901967),(1052,222657145061452),(1053,15237560095721782919194),(1054,15385134048311459332122),(1056,9371846778646742966353),(1057,1026930671908069381),(1060,31131979875570177766735876),(1061,218259904036963),(1062,2250764014361342476316),(1063,56826322452096741604319761990206873621),(1064,4575067281746162974748),(1066,3350845),(1069,3350847),(1070,1153060604975915181),(1071,3252549),(1073,3252551),(1074,3318085),(1078,3318097),(1079,76473302878739515617616004),(1080,15200585535083281694728),(1082,140750240473255),(1083,3481929),(1084,22079807592),(1086,3763586205431351590988),(1087,1153054010859249821),(1088,9445872508950864896200),(1089,4464575988282216226838),(1090,140204712960181),(1091,33853243727977340482420752),(1092,7221300422609028972431230869250068),(1094,8560329696077853819015),(1095,4612068855185597153309),(1097,17181409343),(1099,188572754493520),(1101,13490266260),(1103,3514711),(1104,940908182781512208340898259004),(1105,107598382910851808959569961),(1106,1032473428561865710277509947433),(1109,959377234770149510),(1110,17114243184),(1115,3514721),(1116,117112082825397),(1118,1026930674324283433),(1119,6247130727656345772875136406437892),(1120,6247130727656345772875137815838726),(1121,73752887527039391577047177),(1123,128150748948012475185659933),(1124,3481957),(1125,125355601207437),(1126,20771479603946580317128939724305834004),(1128,108313439240333),(1130,136904768676053),(1131,1153054010859167901),(1136,77380587633871627382128813),(1138,14093884498192559104071),(1139,314473646385435442613838397520),(1141,4464621031974131597329),(1142,257522661737839327822798422036),(1143,136905372737737),(1144,1860053722890649650),(1145,633901773896676373164203933900),(1146,574473093641759578005508784260),(1149,1148541614467727510),(1150,1040442026653720711),(1154,1031423831812767891),(1155,8892344063958369771656),(1156,32946549349750620708782124),(1158,1153045214363574429),(1159,8486403092793753395252),(1163,572025878461530172),(1164,77380661380311127124476073),(1202,1144031963700273247),(1213,9371909852130196578344),(1227,1116974629257904180),(1228,8744567407048492089396),(1283,12618036868861838114889),(1284,12618036870511105556559),(1285,131949516365927),(1286,131956831363177),(1287,117658348609669),(1288,1720444885033271358),(1289,1540282755446382614),(1290,779213455781740692),(1291,14021056788619290386500),(1292,4612194980716322824228),(1293,1720444882952806462),(1294,69823140833611887920095368),(1295,13490077833),(1296,140202833838288),(1297,3416421),(1298,13171484235866900856880),(1299,8560320698775009566884),(1300,1148536116574019782),(1301,3383639),(1302,3416445),(1303,194072191909948),(1304,4612235516962065334352),(1305,4686036004055785652256),(1306,14093884498193834369086),(1307,1153061708313116883),(1308,1228933),(1309,119998505593084561550655492),(1310,77379554490082365961134230),(1311,136905708339429),(1312,1540282755446104086),(1313,1148541615004565708),(1314,140202833862860),(1315,9445881522748330311893),(1316,186922815889428),(1317,257517220870620737397615394824),(1318,140202162667679),(1319,12147925126),(1320,3383679),(1321,3137917),(1322,99515734925349),(1323,10671546500),(1324,3121521),(1325,37783433377478385121165392),(1326,141303955292256),(1327,9445872512251077689564),(1328,13490167941),(1329,12819202207),(1330,13208364209916567396422),(1331,210564597743672),(1332,4686036011203483385912),(1333,1148557009576755388),(1334,120960574963893),(1335,16711999717),(1336,2810197),(1337,140754200436967),(1338,141295700902008),(1339,1540314091527749702),(1340,1148505326489878670),(1341,140204712886453),(1342,3579091736498884837398),(1343,4686022494356415168544),(1344,140202833854684),(1345,12654961887705280823366),(1346,140754200109225),(1347,140754199846984),(1348,140748830736456),(1349,107598235323379625314820132),(1350,140745542008872),(1351,3416405),(1352,2892117),(1353,73753182891143743537709225),(1354,3579091736498885148704),(1355,9335097462319832473764),(1356,74357498236005668642955430),(1357,1932097572764778528),(1358,1040449725517078678),(1359,139104933036257),(1360,3449173),(1361,115465033918161135642271766),(1362,1153054008510218409),(1363,17180385341),(1364,29319919496390568237596692),(1365,9003024534998502449353),(1366,9445881522748867313852),(1367,15385147569556574478372),(1368,38388006967746293205008422),(1369,140754200436937),(1370,1112523260997050516),(1371,12483698857),(1372,990909029768831124),(1373,140753663131817),(1374,1153054010859290825),(1375,900801844728102964),(1376,9999908916),(1377,9445872508951536042172),(1378,103366241058973),(1379,139104663568468),(1380,3320765255823988736044),(1381,1148557009375584445),(1382,140754200461527),(1383,1720513059183648862),(1384,968384434159108228),(1385,846776247359185044),(1386,9408965512753543889007),(1387,77380661380311127191584943),(1388,633902378470253129724186722479),(1389,140754602557599),(1390,120960709206197),(1391,1153061704957296812),(1393,1080989263015518249),(1394,77380587606836832189685934),(1395,121510330744989),(1396,1044947826982305928),(1397,105015844151461),(1398,3416373),(1399,139104395829405),(1400,348491185633614271532824725550986867015700),(1401,140749636362385),(1402,257522057164249056065618214932),(1403,3579051200253008281620),(1404,1531270607113969684),(1405,140750106124433),(1406,3514709),(1407,1085495064887853192),(1408,1153060607592603709),(1409,3449209),(1410,22885113912),(1411,7268562148430935687188),(1412,8302003219252859027591),(1413,1013431426489106636),(1414,123709890928846),(1415,1013428126947205270),(1416,3383655),(1417,1720444882952871998),(1418,77380587593335931865440432),(1419,222105241501740),(1420,17114800372),(1421,140754602598545),(1422,1144019321397502110),(1423,38388006967746293205024816),(1424,8560320698775009263749),(1425,9002993009801110864020),(1426,1153045213625245893),(1427,633902378470248625024578281678),(1428,633902378211994207992644591822),(1429,115465033918169381509677135),(1430,22885113960),(1431,1044934630963486856),(1432,118207634522244),(1433,14429642884),(1434,12147990664),(1435,954846142989500446),(1436,1085478022457639048),(1437,140754468339869),(1438,3121529),(1439,959379434061930644),(1440,117107988676740),(1441,14295408774),(1442,13490110609),(1443,136905708339413),(1444,10537312390),(1445,1157562007659987028),(1446,10537205893),(1447,235851754487888),(1448,13208332683068834390054),(1449,11363568181163262910484),(1450,3449175),(1451,314473646385412919117069566022),(1452,3449161),(1453,9445881522749001547998),(1454,140753394696365),(1455,3320765255821304053764),(1456,99136086640987943144570948),(1457,623995533130310267332200071364),(1458,76171182140357687318487176),(1459,139100905971886),(1460,4612235510913610252320),(1461,8855473082259450224692),(1462,7708197100478707265419444872511524),(1463,12618144956902162448454),(1464,2793801),(1465,1139531116677685405),(1466,76473561146694288360972484),(1467,210562987049040),(1468,841872979896963243124768546898),(1469,732891939054749636707565772838),(1470,208915733127276),(1471,1531270608053510173),(1472,107598124629397786098835497),(1473,140750240481341),(1474,131956697178221),(1475,633898146676441616215547707565),(1476,4612235510914549776416),(1477,9445818464106941382829),(1478,4685909891720340357152),(1479,633901471333153050184327495884),(1480,140204578291884),(1481,3514697),(1482,105016045330589),(1483,140749300818077),(1484,12987016787982039646225),(1485,127008023044168),(1486,9187541525778134745284),(1487,1531279404348096585),(1488,1153058410315186357),(1489,3121493),(1490,4949482416688577839808586030161940),(1491,14021056788617746677780),(1492,4685909891720541683732),(1493,140750106255527),(1494,13909227868335211053076),(1495,631425591254555267487008948396),(1496,8191210155471250104470),(1497,208924055150717),(1498,8855464086055177527368),(1499,8412616116498780954676),(1500,33854018585804027250196524),(1501,125357748035653),(1502,1711436586065436741),(1503,8892393620595224207441),(1504,99517815898244),(1505,1040433780048076967),(1506,99136086609449551411879944),(1507,8117414171977157157004),(1508,562996686692442132),(1509,4612235516961259929620),(1510,14021056788619290386452),(1511,13134635782615975370820),(1512,217709342736460),(1513,12685058222),(1514,1878069769795043388),(1515,3481969),(1516,34156213156237183216386080),(1517,99136086627470547662479430),(1518,9408830389920510238877),(1519,2924873),(1520,126033652947593186630729748),(1521,38388006967746293204910118),(1522,9371972920119111884869),(1523,900799097895395409),(1524,8117414155483744444549),(1525,8855464075059792781364),(1526,1720444882952634419),(1527,77078245480485829578571935),(1528,186930197864530),(1529,9445881522749001547966),(1530,12618144956902162473030),(1531,7822131125819473125460),(1532,108311694352518),(1533,9372026978707803414633),(1534,108312969494662),(1535,8117414156583860076691),(1536,208915598377011),(1537,126035128763682476284878877),(1538,1031445275242299525),(1539,15790975910037904859156),(1540,1139547611433173224),(1541,38386973832974677473402909),(1542,9933226007),(1543,139102516822173),(1544,4686035998005518393373),(1545,131956697145449),(1546,1711436586065731685),(1547,136905708339381),(1548,67103426624814251014062222),(1549,1927609368179515493),(1550,4686036004055785652304),(1551,13134568226422339821604),(1552,2190757759251544524219286053765156),(1553,1098996520874180756),(1554,9371972920119112179817),(1555,9445818464106941358256),(1556,8412616104406569263134),(1557,1026918033095172228),(1558,9445813959957289730236),(1559,1026930674324349033),(1560,13208364209916567248966),(1561,124825649627337670324174870),(1562,140750240522385),(1563,1112523263144796356),(1564,125357748330601),(1565,9445872513349582291125),(1566,86869942198359),(1567,8412670170691841892436),(1568,140754602655889),(1569,99136086640974748669059080),(1570,1080990362527146085),(1571,563017031751270456),(1572,99136086640974748803473425),(1573,14093884496544566927454),(1574,563016480854794300),(1575,572025880273813564),(1576,140754200477909),(1577,136905708282069),(1578,1148553161084879025),(1579,74357793311820262300000297),(1580,16712114228),(1581,9445813961054250926224),(1582,136905574064343),(1583,136904298913973),(1584,3121509),(1585,1607853794636169276),(1587,9076811512392852299974),(1588,1108009218089869510),(1589,1148541612856877204),(1590,188571949088788),(1591,423386199433068564),(1592,12685000861),(1593,4686035991410395021332),(1594,959377233696587923),(1595,9003038032051945513128),(1596,117112149426308),(1597,1144046262788087982),(1598,38387490413869084560539692),(1599,124825428261900238379884582),(1600,136905574113481),(1601,990909028157669508),(1602,118211795378312),(1603,1535775307192647702),(1604,3800421139085892173844),(1605,134152566751365),(1606,42540427933790804778730348264128422098),(1607,17114734773),(1608,16712007905),(1609,13208422760010325221446),(1610,68010305438936717872816274),(1611,1153045214430601417),(1612,1153060607928934601),(1613,25703686248),(1614,4464580491881843671062),(1615,37782916805580179890470932),(1616,3449189),(1617,4464580491881843695638),(1618,75564874335441879278280861),(1619,4686036011203080994878),(1620,59155595265130047685563758155202838564),(1621,103366240837765),(1622,9076843046387409870919),(1623,8117414171977157157012),(1624,4464580486933705588756),(1625,544992736160948244),(1626,8855464055267173736489),(1627,1035937873579024425),(1628,140753663148213),(1629,95668787273879),(1630,105014636109975),(1631,544992735355641876),(1632,77380587633871627650638012),(1633,8855473099851636269140),(1634,124806717800596),(1635,140749300924575),(1636,9076843046387410083975),(1637,3449191),(1638,1139534415078768788),(1639,28723585128),(1640,118211795779765),(1641,124807187701924),(1642,41211057936378048911392574108870181030),(1643,1148555909729329329),(1644,16980091054),(1645,1135011022027219100),(1646,9076870068535266418886),(1647,9002970490149545255045),(1648,1098995421160833157),(1649,1135037413527888044),(1650,134154714497157),(1651,16577634437),(1652,136343267483689),(1653,1153051811836035277),(1654,136351521906729),(1655,8892371100950437871782),(1656,99135754491495030840434705),(1657,6653194911105790318808796435390481),(1658,139101040255119),(1659,9003002017000365129797),(1660,860283745827127432),(1661,1098981675319574661),(1662,1153060608130064552),(1663,1026941673467609245),(1664,15385147566807795408932),(1665,3136320334185749331972),(1666,99136086640987943144554504),(1667,126037453485805520191922244),(1668,1080994217999442085),(1669,77380587620358628872519861),(1670,9076766473646993752159),(1671,126033652947595385855451156),(1672,140754200223957),(1673,9445881522749001416894),(1674,12483698833),(1675,12617908287),(1676,1720444883154198590),(1677,9445881521099398504638),(1678,111225344864159682825683021),(1679,1130538760830238870),(1680,1585320401255530527),(1681,12483698704),(1682,37480722248671019093557292),(1683,186923084324884),(1684,572010485097414688),(1685,1585336894333083680),(1686,7674750867053080666247),(1687,38386973832974676936359956),(1688,1148540514956067020),(1689,124826092371712337643085874),(1690,8191210140077483237511),(1691,140204712845471),(1692,887303695062114436),(1693,7674777890300112208007),(1694,77380587633871627382005948),(1695,1148536116574019785),(1696,1139527817807634633),(1697,1148557009710989502),(1698,1153061704957296799),(1699,13208440776058035019846),(1700,1585329197751574560),(1701,1720444882952609823),(1702,111225344855152483168288847),(1703,140750106263615),(1704,66498779337645890406162580),(1705,968387732626989206),(1706,208915598377019),(1707,208915598368797),(1708,9408965508355497582782),(1709,1720444884831576111),(1710,1148557009576886460),(1711,968373434143703152),(1712,37480832969667857997201452),(1713,1148550408748531871),(1714,1040453574143418569),(1715,6937316976387409642887842747416583),(1716,25390246441303524251942918),(1717,1108007568553975958),(1718,9408979023553701462238),(1719,9408979020803647135934),(1720,208915598286893),(1721,15385147564608570695757),(1722,13208337187768711176199),(1723,13208337187768912715823),(1724,4464598511229094789156),(1725,108202698242201286787850313),(1726,9298163434072474353694),(1727,1085491219885859020),(1728,77380661380308928101482672),(1729,13134568226422474448964),(1730,17249050736),(1731,17247993968),(1732,200664764760108),(1733,307042983687456031321362907180),(1734,141295700902000),(1735,9445881516150925017278),(1736,9076870067985376272585),(1737,9003002018100078477460),(1738,122609975935006),(1739,115465402853049207104331808),(1740,114861087508177387602190381),(1741,940942028867007175288410374204),(1742,99135754568059523376398344),(1743,76473450488747290592059524),(1744,1040449725718405270),(1745,11879186448),(1746,14610325770565971460142),(1747,1720444884026376251),(1748,623995532539951397781544075412),(1749,8154420226473410658320),(1750,14021056788617746849869),(1751,126045569810015116986081365),(1752,33853944789827131569438764),(1753,33853944789827131569438781),(1754,9445818460806795624557),(1755,208915598630972),(1756,186923084324932),(1757,139103053660317),(1758,1148553161084747948),(1759,14056905430107817787460),(1760,1148550411634450633),(1761,8560329699926614810760),(1762,132505782591689),(1763,73752887671172173986431108),(1764,1035953266741813289),(1765,9445872508951535780027),(1766,4686035998008270094368),(1767,4686035998005988163615),(1768,1824027674583752780),(1769,1783495277937418316),(1770,1139532216391082190),(1771,16174760113),(1772,1130537659036631188),(1773,9076798001593969721415),(1774,126037194979186909125451844),(1775,126035128889807458127224900),(1776,15385071003414905503812),(1777,981902929958609095),(1778,1661881595122548768),(1779,279807093712985205292776423456),(1780,208915598770267),(1781,70126110207819738898301060),(1782,9187519004480523280552),(1783,8892375589155761168519),(1784,1044949476249747589),(1785,70126110207823587592184006),(1786,3579091735399373209620),(1787,1720444885033402462),(1788,8117490733720443977873),(1789,7674638264415529607308),(1790,77380587620352029118341288),(1791,1144046262788169902),(1792,12544276920213017632850),(1793,107599010100150317097787465),(1794,1067478469435760772),(1795,12027664488512367419431),(1796,277331515718200808123054522372),(1797,56494461720635688431518377297777827901),(1798,98967322140813),(1799,13208337187768711651407),(1800,12986944721041146249247),(1801,140202431144134),(1802,42374132388109497791104689175079125030),(1803,23690420328),(1804,544992736026804256),(1805,1076486768202145926),(1806,981886983952621719),(1807,207264452165664),(1808,16712081609),(1809,515044718975902386180072808580),(1810,1153045214564835529),(1811,38388006967749042185756752),(1812,1139534415615606988),(1813,110510717608068),(1814,13490364549),(1815,139103321890964),(1816,206716307038281),(1817,1540353673946349638),(1818,1139534415078654100),(1819,9445872513900143747292),(1820,4300366066397728973297321344311428),(1821,64080447947945132453707920),(1822,6678284371163511169097),(1823,140203907670193),(1824,1035941177416278153),(1825,609136020865038158979241525385),(1826,309519165997544756920166334510),(1827,1085491219885859022),(1828,140204444524769),(1829,1013431426824708302),(1830,1697910392141512736),(1831,4464580493531580858400),(1832,8855464068462723014696),(1833,4686035996356855111709),(1834,1148557009711120574),(1835,206716307120201),(1836,4464621025928227135520),(1837,9933299845),(1838,10537279621),(1839,7010550965365929853073),(1840,16980582646),(1841,136905708314825),(1842,9187514494832574906515),(1843,10671423623),(1844,10671497351),(1845,13208377720165357969481),(1846,14093884491596093440062),(1847,140754602655916),(1848,92918800089223),(1849,14429520007),(1850,14429593735),(1851,1035937876733272169),(1852,1212551),(1853,1613957),(1854,140203907219615),(1855,30225949719762040749342724),(1856,68916630976875698041798824),(1857,73752887527039391577047172),(1858,68623971428218807656865558221071826988),(1859,959370086871089300),(1860,73753367372096930460377261),(1861,8855193826645483528232),(1862,1153058410180968679),(1863,31133566520765790011670601),(1864,9003074085041173471396),(1865,1139547611433148645),(1866,1108003720128938134),(1867,1080995317645303982),(1868,9445818464107209556049),(1869,9445818464103182475345),(1870,140748159950993),(1871,140204712829085),(1872,93089354384378223936118804),(1873,1121527164602982497),(1874,14093884491595489370191),(1875,9445818463557252530364),(1876,1153061707238858909),(1877,104466222629009),(1878,1148555360644874430),(1879,9003042553245503996105),(1880,77380144848956865694474416),(1881,267426484283635822124312592404),(1882,1531279404348022804),(1883,13134590746619634556964),(1884,1153054010859307209),(1885,1153024870847832212),(1886,136904298971356),(1887,1098999269653364869),(1888,1121517267790217349),(1889,11342684293),(1890,9002898420463094104198),(1891,12987016787982039638033),(1892,1031427680908943508),(1893,9445881521099398504670),(1894,140202162692255),(1895,1040449725517054102),(1896,70126147096801536703266948),(1897,1153060608667254941),(1898,1153060609002381469),(1899,110512261218452),(1900,9445872513900345000093),(1901,604186376475677435718452682900),(1902,1031441426750709908),(1903,9445881516149314142367),(1904,9335178530960543547549),(1905,140204712960173),(1906,1153045214564835473),(1907,1108003719927685270),(1908,1121518367436087446),(1909,1098995421161300116),(1910,1148544913002610895),(1911,1121499673456427156),(1912,1013427027905642644),(1913,1108007568553951367),(1914,1121518367436087431),(1915,77380661380308926490812592),(1916,1108003719927357575),(1917,1044931881915957383),(1918,1139528917520589001),(1919,139102651064477),(1920,103365905580191),(1921,193528073035870),(1922,8560329692229227577479),(1923,1153060607928934588),(1924,139103322226908),(1925,1031448024156020871),(1926,1031445275242733716),(1927,1031445275242733749),(1928,118209647952019),(1929,1098999269652856979),(1930,1153049059701104804),(1931,77380144857966262831538351),(1932,125908377215123),(1933,9003056070092773687460),(1934,140750106206353),(1935,9445872513900143747260),(1936,1153060607123661005),(1937,936859236700815493),(1938,1135039063399170237),(1939,1108007568822427783),(1940,127008023060627),(1941,77380144848956864486310063),(1942,9150634525732254580777),(1943,7933032307332180639879),(1944,1585320400987086877),(1945,120958427046042),(1946,544992735221399620),(1947,1108007568822427798),(1948,8892375602350102446216),(1949,13490110599),(1950,228706539601976),(1951,4464503925739234983958),(1952,9335137994716412084412),(1953,1148557009375502556),(1954,1139547611433148585),(1955,1139534415078768836),(1956,1148557009039925461),(1957,117110136520868),(1958,13221675141),(1959,9371954918370355814558),(1960,107598235332395619655786537),(1961,13490266262),(1962,4464575992129231691817),(1963,604186074244249544311061151885),(1964,71637415128354257066598598),(1965,1144046262788145329),(1966,1031427681311695017),(1967,1085494515534733448),(1968,139104932913353),(1969,125359158239381),(1970,9408911461862038323398),(1971,887308094182588581),(1972,886453928013460644046087454726),(1973,4686036005155297280032),(1974,1139543212715376797),(1975,1842018980395655174),(1976,549711270947250233615007760526),(1977,123709689569481),(1978,1080990362527146057),(1979,67103500272163014149587092),(1980,792726454291046533),(1981,87421107634311),(1982,135803981824147),(1983,1711436586065240093),(1984,1711437685778194461),(1985,1711436586065240109),(1986,12986944728737794744337),(1987,12986944728737324982289),(1988,17249050750),(1989,15385147538217070116909),(1990,12027736547755672788998),(1991,1585336894332600351),(1992,881451091072486304541118472233),(1993,42374213577183543791396743290506854422),(1994,3006791),(1995,1098994319703179412),(1996,42540427933790804778689814218281549996),(1997,1148557009375518910),(1998,99135939067026007887781958),(1999,140754200223925),(2000,1153061705090981983),(2001,1067469673342738564),(2002,631423777755100336306609701014),(2003,14093884498193632993367),(2004,140204444549301),(2005,117111478722729),(2006,125906632220841),(2008,61149660439599438101339783251677216848),(2009,1693419987928547369),(2010,175378145067084),(2011,72544293960510362747117716),(2012,77380587633871626576560285),(2013,140752589652175),(2014,11342610565),(2015,995412079304810661),(2016,13208413752811003355174),(2017,1031445275242807497),(2018,1121499673456427141),(2019,132506252427473),(2020,1878056575655624777),(2021,36573732668496475066900521),(2022,633901773527669423098173825172),(2023,980486596373007170792585642030),(2024,257522661737848336671320866857),(2025,1153060606586691772),(2026,92918531563652),(2027,108202919607636519910301769),(2028,108202919607636520111628361),(2029,1085491219550249117),(2030,9371702663459204046949),(2031,544992736026689568),(2032,954862087519248519),(2034,38084705520614419095715870),(2035,12618036865013211799574),(2036,9408839397120100843670),(2037,111225861386506744800010288),(2038,6896266878942124295349158897827844),(2039,15385147574503101579341),(2041,12147892357),(2042,14429888659),(2043,14295670953),(2044,4464580493530171179025),(2045,140750240563369),(2046,140202699489439),(2047,36574175444404036694171677),(2048,103915996979369),(2049,1080989268317249641),(2050,4464580493531580456989),(2051,711654512695975969),(2052,77078245480481981489201327),(2053,1153024870848028841),(2054,139103053717710),(2055,9933308036),(2056,87421308944516),(2057,87421107634308),(2058,128104447385748),(2059,1080973868241920017),(2060,13577312602188096593959),(2061,8458527408431780868292013197697044),(2062,61147003104704681136616215439278194764),(2063,59152937982236026147248892085931458596),(2064,1040455223679312073),(2065,1720444884026613847),(2067,123708548235321),(2068,38386900045993434027507756),(2069,123709689569425),(2070,633901773896676373163666931885),(2071,1693419987928686648),(2072,13909331477518141268036),(2073,8265145769249180598430),(2074,16712130662),(2075,136905574121574),(2076,126459139006569),(2077,9371954918371362455710),(2078,59485062437019033558818971714073042948),(2079,108202698242201285311119367),(2080,1121506819946389668),(2081,8892402627796626940069),(2082,2656412220204165152772),(2083,16712130686),(2084,1153058410180968574),(2085,111225344864159682557190192),(2086,11342626951),(2087,140749300940957),(2088,2292159902540267738383500297412612),(2089,633901773564580930594388123824),(2090,93091014604860055328464916),(2091,9408979023553701068989),(2092,1044931881915957381),(2093,71939646596761015184359593),(2094,140753394712749),(2095,8707908163811694452869),(2096,12618144951404268740681),(2097,1148550411634647206),(2098,1918587497101152796676),(2099,1783478785128718412),(2100,222854899623056136557652131844),(2101,102762015473036649294258205),(2102,116561924391109),(2103,120960574890117),(2104,609138438938087850119192182918),(2105,963883583378350217),(2106,14020088505349865512981),(2107,14295728309),(2108,30830929165428868883472390),(2109,1204360),(2110,4464580493530640916497),(2111,136904567349449),(2112,140754200338633),(2113,1148555360645005502),(2114,13208765042928458195045),(2115,14905532195049400811564),(2116,14295302277),(2117,99135754595085519656919108),(2119,604186074354943536044875022504),(2120,86321730224261),(2121,1148557009174192318),(2122,15100870713),(2123,86321730224262),(2124,1139534415213011077),(2125,1035945575865442455),(2126,13134550210374361653293),(2127,118208171507848),(2128,31131795439656287464644612),(2129,179771359150084),(2130,881444743842984925567394422825),(2131,122060220711071),(2132,135802303979684),(2133,609136020496080757307890385044),(2134,31133566489239492303028265),(2135,1711437685778645052),(2136,229253879316548),(2137,886468435344661454830715985993),(2138,314474552969101674194794111049),(2139,1585336894333050960),(2140,12987079847173117632585),(2141,14295474326),(2142,1715926989070286921),(2143,37783433354955437638303817),(2144,127008492937375),(2145,314473646385417427664969064521),(2146,10067517575),(2147,93091014622876103306788905),(2148,1035941177416278159),(2149,810742502202318997),(2150,11363757331797856657444),(2151,14093884496543895789647),(2152,732891937652797084356793671688),(2153,1711436585125765173),(2154,14610393325660497461292),(2155,14093884498193834369118),(2156,38388007003775639510040632),(2157,13577312605488242360365),(2158,1010270297401734464000242696237),(2159,1711436586065731661),(2160,1697925787183620173),(2161,15385147574503235821645),(2162,990909025943101573),(2163,8117454704923425013893),(2164,13208422760010325221414),(2165,945894393560867997995703713830),(2166,99135754491495030974652433),(2167,117111478624413),(2168,92919269867653),(2169,936859235224002702),(2170,13208337187768711503919),(2171,117108055801989),(2172,1585329197751713865),(2173,8191250672474398048391),(2174,14647097629632178044934),(2175,54172044679000361373051270024059551785),(2176,13577312602189103489072),(2177,1842001388075270148),(2180,7708226876019855663208126684438576),(2181,563016479982190648),(2183,1139544860908814462),(2184,6004321182859828947085543893696518),(2187,17249067104),(2188,402911604467389729154190864634551765876740),(2189,49187358565167906968323662714765377540),(2190,63145794036036813738361168217220915228),(2191,30225949715258441121996806),(2192,7010605008561659625614),(2194,139103321890992),(2195,8301850081467332263966),(2196,2089311044680134223620899460161575),(2197,945863570601637366855120183390),(2198,13577312604388730724423),(2199,6442917929),(2200,139100368830560),(2202,1212439),(2204,1148550411634647238),(2205,732893450322704615037775151112),(2208,207263781003284),(2209,16980090908),(2212,1783487578738401321),(2213,1720444882952626235),(2216,81372182741044),(2218,1711436585125765149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570541,get4 s2570541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe0aa815702fd 0x45543e8825b0ece 0x205411987f301e2 0x10c88d8203101a) (w 0x46426c8039007a 0xf689780031ace 0x455482282870181 0x5f483291190f9e)) (q (w 0x2672060c0cf02f2 0x44744d489a307de 0xe543f380e5134a 0x104c01e80c109b2) (w 0xffc20683670822 0x5c01f85490a86 0x1d3c32d849f06ca 0x240c3f68805104a))) (q (q (w 0x23dc51588f9145a 0x23fc5eb89011726 0x194051912f0e66 0x26a464789ae807b) (w 0x1a3414186bc807f 0xf425b40c18d6a 0x44bc39988f9151e 0x2f4a01ec0a3093e)) (q (w 0x1ebc3fc836104de 0x1d8c18886588147 0x35d45e286dd0ebe 0x3f9c1ce805f11b2) (w 0x10040fb88330faa 0x16340ab876682ab 0x3940aa840d0822 0x5c32d852f0a6a)))) (q (q (q (w 0x23e4516849f1e6a 0x2e4c47b8b111456 0x5563968901116e 0x1fd47f380cf01e1) (w 0x5f600b840103ee 0x104488e803f19d9 0x2f5c0aa817d081a 0x23dc47f8a2d1456)) (q (w 0x1d3c79a872d11f2 0xf4032872b093e 0x196c29785370a6a 0x447401f898a82ff) (w 0x5540be840d0822 0xf4032849f1e6a 0x196c29785370a6a 0x23dc51588f9145a))) (q (q (w 0x5fc39988ff17ae 0xfe897803d8e9e 0x31ac051c0a30f2d 0x268c0bec7af02ab) (w 0x12da0bfc98b135e 0x151c3a290e304c2 0x127c0bf854b0a82 0x38432d852d00ca)) (q (w 0x2a3c4818825007a 0x2e4c47b8a2b11f2 0x1d3c01f87331202 0x1ebc754403d997e) (w 0x5fe38d877a807f 0x221a11ec11920c9 0x262a130c2830502 0x7fc0cf828185b2))))) (q (q (q (q (w 0x98489a84d90072 0x55c564858d039a 0x209407083030622 0xd840d789ae84c3) (w 0xec133827f067a 0x1a1c200885b044a 0xee0e6883911c6 0x262c19e8bd306b1)) (q (w 0x136401c81ff04fe 0x2b2412b81cd0076 0x1d9c2d686570c92 0x7446ab882504c2) (w 0x14d429790670f9e 0x2c4451589030a72 0x28b448088b711ee 0x1d9a01dc72d11f2))) (q (q (w 0x43fa0e6cd0114aa 0x46405f84d904b6 0x218c3e780a103a2 0x2865e88fe51592) (w 0x169c6b3882d11e1 0x28ac2778de90b5a 0x16b40508766817f 0x2f443e78d670346)) (q (w 0x28ac4818805104a 0x28b46ab88f71622 0xa02050c72d11f2 0x67c2d687670606) (w 0x152426c82bf1ace 0x44bc05f80a10866 0x38432d80650076 0x240c41280eb01ca)))) (q (q (q (w 0x2e7c47b8a2b1ae6 0x127c54784b7007a 0x1cb447c8a2d1aae 0x2df41588d328077) (w 0x355c01d87451b5e 0x23dc5478a2d096e 0x196c24f872d11f2 0xee072803d00ca)) (q (w 0x1e5a050d09d0625 0x14b419e89af035e 0x192489486b90cee 0x1d2405087670cae) (w 0x136483c859f11e2 0x3c400180cf01a2 0x28ac58887f110aa 0x419c2008a23145a))) (q (q (w 0xdac1b888f911ee 0x14bc79a872d06e6 0x127c29c85350a6e 0xec01e865b00ca) (w 0x44a46bb81fc817f 0x136421990791592 0x16b432b8d6720ca 0x442c3b187670e92)) (q (w 0x240c41280650cb6 0x2c445158d73145a 0x12dc1b98b9f11ee 0x127c39688f9151e) (w 0x1d2405040e5807a 0x41e42cf88f10143 0x1364078800301a2 0x100411e87f110aa)))))) (q (q (q (q (q (w 0xe5158fe517a2 0x359c47880d10fdd 0x13bc6f485ad0b4e 0x2843af41ff9456) (w 0x1fcc2d485ad10a6 0x33c15f80f11ace 0xc219854909b2 0x19489780e503fe)) (q (w 0x209405f803b0cb6 0x35cc5168a231206 0xdcc5cf88f71456 0x1cb447c8a8f096e) (w 0x23c2001c03d093e 0x1fd42d380f101a2 0xc3a28daf16fa 0x2a3c51684b706e6))) (q (q (w 0x127c39688f911ee 0xec01e80650cb6 0x1e8c6fe4003997e 0x26b46a1898b064a) (w 0x44c44c7403b867a 0xec4d740a193ca 0x28401dc5390a6e 0x14b40328cbf01c2)) (q (w 0xf42d281e90cb6 0xea050c0150006 0x12ec07091510a5a 0x28439988f9151e) (w 0x7a432d8065093e 0xe01e80030b4a 0x2abc3b382390359 0xd7201dca2d0c92)))) (q (q (q (w 0x1eb44f0403da002 0x28b40e640658f5e 0x2fe0e586b88143 0x419c408803b1159) (w 0x1cb41b9837111f2 0xae424f89ad1e6a 0xc4bb40e58006 0x6b60be897c81e3)) (q (w 0x28a0e6cc8f13c1 0x734647896d0692 0x28447c40a380ca 0xf2050c6490e5a) (w 0x279489383490f5e 0x6b405180a112e2 0xf40708cbe807b 0xf6296800301ca))) (q (q (w 0x25b40768ea912a5 0xcf41b040a3932a 0x6bc051c0a3054a 0x41d401d40e58a5a) (w 0x26b45168649155e 0xdcc1b890671022 0x1cb447c8a8f096e 0xc24f80f101ca)) (q (w 0x250201dccbf007a 0x25d43d780ed1d52 0x28a072c95b12fa 0x10bc6a640a380ca) (w 0x6b63248de91fca 0xdc40d6889b1379 0x28b45eb8b9f096e 0x1cb447c88ff151e))))) (q (q (q (q (w 0xc24f80e50146 0x38401d803d0a5a 0x73201dc9af197e 0x384050806502aa) (w 0xf40be89e4807b 0xc841a1403d81c2 0x39ba051c36106c6 0x28c147829917a6)) (q (w 0xf601e8cbe8147 0x3961b082e706c5 0x25120aaca711fcd 0x7364c581ad81da) (w 0xd1c15287af209e 0x1ebc4d482a506c2 0xb145db41ff9346 0x28b468087d70ece))) (q (q (w 0x7fc324872d11f2 0x32fc2d280e11136 0xf407889ad0a72 0x26bc01d85390a5a) (w 0x20431b8f388077 0x4d41ca8a76807b 0x41420ffc081120e 0x240445b8fdf1a92)) (q (w 0x55c176423d8e5a 0x1d9c35a8d7104ba 0x5c0fb81f92212 0xd8c14c834284b7) (w 0x1741ed426186ba 0x202c7b787ff033a 0x5c884868b03ee 0x3202ec0e701da)))) (q (q (q (w 0x25b4090826780ea 0x9d429c8133042a 0xd0c3ca879b00ca 0xc845e986fb0e02) (w 0x1c6c7648ab705be 0x27ac2bd8fad036e 0x3b0c4a740658a5a 0x474090906b001a)) (q (w 0x28b44f7896904b6 0x2a3c25b88ff17ae 0x28ac08a84d911f2 0x96e24f872d11ee) (w 0x1bec38086471f61 0x331416f85c706a6 0x96c0db871b1d92 0x8f42c081330146))) (q (q (w 0x2f5c25b8365002e 0x1cb447c88ff151e 0x127c29c85350a5e 0x96e07082b90a5a) (w 0x12dc51683651141 0xc0c3968b2d11f2 0x6dc38d8ec9198a 0x127c12d89dd13ca)) (q (w 0x5f629680e102fa 0x3840be8c8f00c9 0x1bec2e48f9280cb 0x64418081150242) (w 0x2adc5c88143031e 0xd6414782a30532 0x1ac0f3417d8692 0x96e10f82171232))))))) (q (q (q (q (q (q (w 0x18ac1a181b30cc6 0xd1c15287ad1322 0x198c315825a850f 0x31c41a1894f0366) (w 0x3b41a382a50f5a 0xa941b18361050e 0x3c403289a90f5a 0x474133425b8076)) (q (w 0x257409981391cf2 0x9fc02e426781c2 0xd240be835912ae 0x23e45168a8f093e) (w 0x23fc5eb89011726 0xd62143c0ed0e5a 0x25c402e827f067a 0x24045c98a2d050e))) (q (q (w 0x5c11e88ff17ae 0x1cb447c8a8f096e 0xa140ce4287893e 0x10442008ac91016) (w 0x1d8c3b38d710e92 0x24045c98a2d00ba 0x5c11e88ff17ae 0x1cb447c8a8f096e)) (q (w 0xc0c4d680ed093e 0x8f42c08267050e 0x23e454784b7002e 0x14e429a852f0e5a) (w 0x3c4032852d093e 0x253202ec25b0076 0x9843d7896702fa 0x3f94219822082fb)))) (q (q (q (w 0x1d8c3b384ef0822 0x2a3c5168a2b096e 0xc0c39688f911ee 0x5f624f852d02fa) (w 0x27944b8803f12ad 0x98201fc52d02fa 0x7e43b38303222e 0x28b451584b7109e)) (q (w 0x1cb447c88f7151e 0x150c2a480ef093e 0x262c076803f135a 0xec032825b00ba) (w 0x170a01dc0f101c2 0xfe31581b30cc6 0x228201dc03b135d 0x1c6c7648cc50606))) (q (q (w 0xec65f405d836e 0xe3403a821e8077 0x298c55b835880cb 0x7e61968aa482fb) (w 0xc6c110c3431ff5 0x8f63d182610652 0x7e619287a303f1 0x96e3d1832504c1)) (q (w 0xee01d823d01e1 0x99e78081b3043d 0x2b947d687551f31 0x2aec147885d156e) (w 0xa1638b8325224a 0x16c201dc03b135d 0x3dc40c942878b3e 0x2ad2059c1210166))))) (q (q (q (q (w 0x35d47b442b18dd6 0xbae046803085cf 0x1764d6805d1349 0x26a2176c6e1058d) (w 0x16940508bbb03fe 0xc4bb89a300ba 0x28ac5168cbf01c2 0x2a3c25b836511ee)) (q (w 0x17624f872d11f2 0x1d8a0ffc6191e35 0x20448342ed85da 0x1c941a690088627) (w 0x1ad433b8796865b 0x1c6c0db81fe8753 0xc641938220878f 0x9863d7822184c2))) (q (q (w 0x60418f82910185 0x606046816902de 0xc66149829d045d 0x32921e4c0ef057d) (w 0x112c3c843ef8de6 0x104e070813287ff 0x113c2ba44ef997e 0x13ba2a1cd1317e6)) (q (w 0xec277cca3022a 0x1526236892c8077 0x20f22a7c1411eed 0x15ec00645978e8e) (w 0x1ac03d8075126a 0x122c31b86d88b43 0x172633e86ba8b53 0x1360c8804d031d)))) (q (q (q (w 0x1320bec14302f9 0x5aa026c17d14c6 0x354006465b82fa 0x1094151809c81ab) (w 0x298c32d816706b2 0x1eec142465b82fa 0x172343c9ad050b 0x17601d85370eb6)) (q (w 0x87a343c6871345 0x6dc7d68631156e 0x3c402e86868d17 0x3dea02ec03b0a6e) (w 0x4742a740f180d6 0x17602e898a8a9f 0xd8c343c29914c5 0x2adc663468d86ba))) (q (q (w 0x1d3e34683290636 0x17427747eb8f76 0x764035821480bb 0x7223f6cab703b3) (w 0x1fc610a821d0c56 0x1e023f9c36d20d1 0x226c4ce47f58d02 0x136401a83d88fff)) (q (w 0x2e4c47b8a2b073e 0x186410d40359202 0x1584204480583ba 0x203e3f589ac901b) (w 0xb1a408c49f1e69 0x169c0e948138476 0xc1c07088f10ffe 0x32fc5be8f83057a)))))) (q (q (q (q (q (w 0x28b48718b11189e 0x1d1439688f911ee 0x151c2a0805d093e 0x268c407803b1022) (w 0xec2a5853712be 0xc52001c00312ee 0x38dc315865f0e26 0x251c3dc8ed48077)) (q (w 0x2f4202ec9bd1372 0x3b544d441d39036 0x104a18ac9ad1b0e 0xc2774413822a) (w 0x13be6eb835e8007 0x177a2d3c28f18e1 0x65c6e7480f98f6 0x205611f884c9023))) (q (q (w 0x3ee240bc52d15a9 0x16745d2481f8f66 0x3a32414c5d70dba 0x6cc54b482d8c46) (w 0x213e52c81ec909b 0xc8c0858ad30cb5 0x196e34985de8217 0x1b5a429c4870811)) (q (w 0x5545cf46998d32 0x19e46494155893e 0x216e1978ac490ab 0x26aa435ca97045d) (w 0xedc361487b8006 0x334c43548878c4a 0x87c1348b671eba 0x204318886b8436)))) (q (q (q (w 0x3c480848a1836e 0x22a685e8762914f 0x1f0418190a90e75 0x26bc3a2849f1152) (w 0x26a2456c7110f4e 0x2864483cc910c6a 0x26b44ce88ad033e 0x24660358e66915b)) (q (w 0x1ef631a87bd0e81 0xd62456c8ad10f5 0x26a41818335054a 0x14dc85c88a91422) (w 0x4122454c49f0e8a 0x30523d2c6350f4a 0x16944d48b85179e 0x22a43d289ae94ab))) (q (q (w 0x246c464891514aa 0x37744488afd1162 0x26745dd89a3173e 0x21ec388849f135a) (w 0x3f523d2c8ad0b4a 0x1efc33948a980ea 0x1bec128841f0e72 0x331416f85c50b82)) (q (w 0x6dc31787111d92 0x72c1ce8828915b 0x2c44402821b134e 0x12ec006888b00d6) (w 0x15ec45680e1020a 0x26744d2862f036e 0x1702402c711093e 0x201443d48299f46))))) (q (q (q (q (w 0xfe23d2c9ad0f4a 0x15c0f348058726 0xb7c13486c3115b 0x20431c90410436) (w 0x1c4421e87210df6 0x100c220880494ab 0x15409b48059bd6 0x6d46f588050786)) (q (w 0x1d04365880594aa 0x10f404086f70e42 0x134c25987a50c72 0x1dc2365c87b0e22) (w 0xb6a3d2c8f319d6 0x1c4419287b52016 0x16cc5ef8bda94ab 0x30222d9c59f073a))) (q (q (w 0x119c2d989a70c46 0x26745dd89a31352 0x16ce7a28a9f0e22 0x42e252cca91173d) (w 0x16ca538cb9f1522 0x21ec3658a55033e 0x29dc19282b094ef 0x23b44d34a778d96)) (q (w 0x16cc4ce8721093e 0x29540cf8a7701c2 0x16ce4d2887b0d96 0x22a4435c1b710d5) (w 0x21ec2d9862f0af6 0x21ac40245b38d96 0x16cc31c80811ec2 0x21ec26984b30d96)))) (q (q (q (w 0x269c33c90b48b67 0x26b44ce89a31352 0x18d43d887408d97 0x17040168fa2900b) (w 0xe4c50e402d8b8a 0x9bc7ad8dff0806 0x77447e83b70aee 0x193c722486b80de)) (q (w 0x56e0ad84b691db 0x306a47ac8f50439 0x12dc0ad8afd0dba 0xd247564a1d8c92) (w 0x29de36e901e94ab 0x262a54bd07b0019 0x15487d45b38b66 0x241e48389a2956b))) (q (q (w 0x170a562ca0f1e99 0x148a569c66106fa 0x334c0164ad589e6 0x1e9c4ff402d9d92) (w 0xdac0ad4ae193c2 0x8bc5e1865a82b7 0x2e961d8840896cf 0x2f3e28185130811)) (q (w 0xfd41fc84410785 0x302602a800c97bf 0x1e6a60dc69b077d 0x170a632c1930d4a) (w 0x31ee31881b9070a 0x1712649c0191a1d 0x2f6a651c6eb0dee 0x127c7474cbf90e6)))))))) (q (q (q (q (q (q (q (w 0xdac25c8a06998b 0x9a40f344b9893e 0x132675c21f0436 0x268a026c29906ae) (w 0x21c2687c87b0f82 0x21c633c839d1866 0xa641ab817d02d9 0x28fe3178a3e9867)) (q (w 0x2872699c3031a2d 0x362432c4a1d86d6 0x119c44b8a069a93 0x3e9c3568bca912f) (w 0x2c5a6a6c49f0e8a 0x26ba6c4c19d1012 0x37fe3d48daf8a6e 0x3a8c52886771f4d))) (q (q (w 0x42e436589a5115e 0x15fc24f83c5143a 0x22c46a685829c8b 0x12ec4458a8f14a2) (w 0x3843ff4d4d893e 0x26bc722ce451a9a 0x21ec3df87a91bfe 0x21ec3df89a91a1e)) (q (w 0x1b745414d0f935a 0x2a0e861839d140e 0x35326ffc6790a6e 0x1ea44d74d4d8a6e) (w 0xc4c592803c9d53 0xd2c5d8403d8916 0xd2e08a8c6e8627 0x2c9625d8a910b05)))) (q (q (q (w 0x3a6a5d8c4850b35 0x3e9c3af85830cee 0x1b6a74dc7450a6e 0x188c3a04ed58902) (w 0xb9c70181d29e37 0x1ce20e9c5350a5e 0x3d163178f398e1a 0x23327adc6231921)) (q (w 0x268a466c30f193e 0x292a64fc9a71eb6 0x4cc09b80e100b6 0x4541ce836b093e) (w 0xc5448c9f02aa 0x26ba525c87b1a1e 0xa9474d89a70bb6 0x2a3c4588afd122a))) (q (q (w 0x127c5cf888b14a2 0x287443d8d0f1352 0x419a2edc49f1496 0x74c6624a1d9036) (w 0x7a42cf839d02aa 0x2244464888b1622 0x292c2ed849f173e 0x420c74b8eac83a7)) (q (w 0x176e14c828f0686 0x21ec68781d3150d 0x292e3de89a283a7 0x26d2544cc9113cd) (w 0x248474d4c9f950a 0x28ac44f8a2d115e 0x281c4d34e979132 0x3a5c5438537093e))))) (q (q (q (q (w 0xa944d2870d105a 0x3a6e38690489d2f 0x21ec31a81d3134a 0x343c5258e971a1e) (w 0x2692525c1d310f6 0x32444ee4e978c5e 0xf1464886ca9d5b 0x3a5c756870d105a)) (q (w 0x343c43d81d31496 0x3d6e31787408d97 0x1c7c5444c9f993e 0x3a5c756870d0e72) (w 0x21ec6878c9f0d96 0x14dc72246cb83a6 0x1b2c525887b1352 0x74e0e989a48d97))) (q (q (w 0x343c0e9862f1d35 0x74e4d686cb10f6 0x1014285809d1865 0x5f40c584510ae6) (w 0xa641518355009a 0x136878832b04ce 0x29d43dd853713c5 0x1b94166417d8eb6)) (q (w 0x115c1e9426795ea 0x292e1df85e68d97 0x2cec195828f15c9 0xba411c88509513) (w 0x295c07f81808473 0x1ed443d418180f6 0x19e454141d383a6 0x1c2c41689a69507)))) (q (q (q (w 0x299433e903c95eb 0x55485888d316a2 0xe7424f836b0b3e 0x1ab45324c3381de) (w 0x42c443988d317b6 0x2f6e1b5859f1d66 0x324264fc19f0b89 0x39164d18d0f8c5e)) (q (w 0x7a46198e97934a 0x30cc5ed8e969867 0x2bd41ce8907093e 0x37fc18a4907950e) (w 0x127c1ce8c0b128a 0x1c2c41689a70eb6 0xb9c2308a1c862b 0x226446983d3140e))) (q (q (w 0x5541b58fc910e6 0xe740f4849f0b3e 0x412431789a7134a 0x241c385882d062a) (w 0x74c54385b303a6 0xc56531835c82ab 0xd8436c827919b1 0x234e2c1845706c6)) (q (w 0x1a1e5cb868706b9 0xcac6638d151c71 0x2b92483c3290636 0x28761b1835d04d6) (w 0x1c844a8832b103d 0x2a1e3858a9f0dea 0x1cde39086210e6d 0x267257ace8d134d)))))) (q (q (q (q (q (w 0x1cde38589a70e6e 0x26a42338a590b05 0x1c2c57a89a70c36 0x296624f87370a6e) (w 0x2f6e4d386151349 0x268c3858af514b2 0x33c252cc0ed150e 0x348c1b14a8788d2)) (q (w 0x1dcc3aa8a871867 0x228c13386470606 0x22543f1870b034e 0x12f444888c910ee) (w 0x42e44c1426786d6 0x22c413389810c36 0x127c1b584bd151e 0x99e39b870b15ea))) (q (q (w 0x99c3858bdb15e9 0x12f654f89a284cf 0x296413389a70e42 0x1154204426782aa) (w 0x142c28f86a30936 0xf9c1f6807d016e 0x39e47e6826b14ae 0xd740998a610272)) (q (w 0x450c4ce8b3b0c66 0x3a3c05bc741128a 0x172c24f84d30b4a 0xfb62bf80ed01c2) (w 0x1d0405b862d1339 0x15fc2e5877d09a6 0x269466089a8816f 0x115638586f52286)))) (q (q (q (w 0x126e4d286271351 0x37fc22ac4550e72 0x127c29b83ed016e 0x384133877d0e16) (w 0x450c40f43ed81da 0x1c2c37a89a3128a 0x3b41f684bd0a3f 0x1b41a5813687db)) (q (w 0x267407f80f3001a 0x2de29b80b7128a 0x408c3bf874d2251 0x26a4326867921d6) (w 0x3d4431985b106e2 0x14dc4bb899d034e 0x2c4452888c90b3e 0x2dfc605888b1122))) (q (q (w 0x1d040aa849f016e 0x267431689a4816f 0x2de3a080b70697 0x37fc25c8c0b08a9) (w 0x127c29b80b7073a 0x2de1f682670e16 0x1e94338876f16b9 0x23bc3168c9915e2)) (q (w 0x26741a581a7002a 0x398437a89771346 0xdc6385849f0e82 0x3f84041890715f5) (w 0x4cc51c813712be 0x3f9c26a81150a96 0x2a7c28f815118da 0xae424f84b31346))))) (q (q (q (q (w 0x2dc1b8839d078a 0x2de0aa826707da 0x1e54133cee30685 0xfb63628c5486e3) (w 0x2f1222acee31cdd 0x411c73044b980c6 0x344a05bc0b7097b 0x147e3a88793089e)) (q (w 0x262a319c3251315 0x42044ce46a39bfa 0x5543198e610d46 0x127c53846a3816e) (w 0x21dc06681ee8d8b 0x167c44c889d1446 0x263c4c88bb716de 0xe741e2849f12ea))) (q (q (w 0x263c6ff8994819b 0x186c4ca41ef9326 0x264406686c51326 0x37fc4c940cd931e) (w 0x3347498615132a 0x186e192899b131e 0x266a362c2b11315 0x16e2066ccfd019a)) (q (w 0x217411787550566 0x16e40f7899a8b73 0x9ac0668e930c2a 0x1ce424f835d06c6) (w 0x1ce454f861b0e16 0x264a066c70b093e 0x26445db89751fa2 0x262a0f7c3c51bfa)))) (q (q (q (w 0x33439081ef1876 0x2dc0aa86a30c66 0x2b9205bc7b50f3a 0xa5414f8755067e) (w 0x2222066c35f1a2a 0x225444887e31192 0x7be279840882ab 0x222219fcea11181)) (q (w 0xd0a2dcc2cf1602 0x2cec556835d048e 0x30ec67e46158656 0x186e19287b5050a) (w 0xd0a351c39307e5 0x17a43a047378cce 0x2ab205bc7b5016e 0x1b6239ccf9b0e6e))) (q (q (w 0xca47e9479d8d22 0x17040178f67071a 0x1c4c32f86130b7e 0x2dc43d481f8b46) (w 0x227608082e29113 0x424205bc0b71355 0x19fc53b48ef80ee 0x352c3c287830d02)) (q (w 0x2966036812e920f 0x20dc357902320f1 0x171241bc58308ca 0x20da437c5bf10de) (w 0x1045158a511162 0x302c637888b151e 0x14dc24f80ed16fe 0x21be389886e906f))))))) (q (q (q (q (q (q (w 0x1a3c7cd87370da5 0x145c54447379c7e 0x3d4435800c94e3 0x7047e9838c90d7) (w 0x102423a86da94ef 0x16fc3a98dd706fa 0x25e440f88bc9513 0x253c3498b1495cb)) (q (w 0x17a44a0860719b2 0x2c145bf4af18656 0x25f430389dc95eb 0x2c163498cd89603) (w 0x25da5aec2e512ed 0x372c5edc9a50c0e 0x222405b83631bae 0x375c57a8af09817))) (q (q (w 0x222424f8c0b0636 0x3942578c0b716ba 0x7ec4bc4af595c6 0x26a430689769817) (w 0x222405b8af118db 0x1b4c32f81c895e3 0x2f0c349821720b2 0x2aec194831b19b2)) (q (w 0x34ba637c2b9054a 0x11b40cc87e50826 0x257c19a82a3125a 0x1d3c1ae83631352) (w 0x1f96040899c8827 0x41ec5078a710225 0x304c7a9871314e3 0x134c25989a30ffe)))) (q (q (q (w 0x2674040874f0572 0x2dc5788c6f0826 0x872209c8890bd2 0x2f0c3f287ff956e) (w 0x2bc420983290636 0x2a22209c8890bd2 0x1c4c78f8dcb0dfa 0x104c4d347e58cbe)) (q (w 0x2a267ee89f08827 0x17a457287e50e6e 0x262430689fe95cb 0x344c28f81ee95e3) (w 0x29ac556842304ce 0x2bd43898af10e4a 0x197c4f841ef95ca 0x262434986070da6))) (q (q (w 0x17a46eb873719b2 0x1a748494ae58636 0x2bc41338cd918df 0x7be0f78ae515ea) (w 0x2772572c737135d 0x2fea660c9e10bfe 0x13cc2a14d2f847a 0x1c941338a6b1a26)) (q (w 0x134c2bf89af0e26 0x29c47a94d138e9e 0x2043a789e71136 0x1c4c689823d137e) (w 0xae426984b31a5e 0x177a538c5e915ca 0x26fc3928d138d3a 0x8740e480810b46))))) (q (q (q (q (w 0x2adc5e19059042e 0x29c4194831b19b2 0xae42f484b303de 0x33646eb8ad694e3) (w 0x27cc32f8f1f0636 0x1d442f48dc90c1a 0x104c53889a695af 0x25d2209c0b71112)) (q (w 0x1f9a538c9910c0e 0x1e1469484b7086a 0x1040678a8f14a2 0x2e346fa88b1115e) (w 0x127c29b8a7d0b0e 0x34a667e8a708fcf 0x17042df8a771319 0x1c4c2d1865f0fca))) (q (q (w 0x22242f484b31a52 0x25d2694c413016e 0x31b2697c9950c1a 0x34a605b88891a52) (w 0x197c6eb86930da5 0xc945388d2f19b2 0x22242f48d290636 0x2aec538c413016e)) (q (w 0x2adc5e182169a53 0x168c7d681b7109a 0x17a44c58c131a5f 0x29c420980b71a52) (w 0x2043ff4d299112 0xc6c1928bc3131a 0x17a45388d290652 0x27ca538c4131112)))) (q (q (q (w 0x17a46e4860d0fca 0xa946a787e69a53 0x277c4b58c13032e 0x2604142874f1142) (w 0x227419289511a52 0x222453889b71326 0x27c23f3c413016e 0x26fc4c487e50c0e)) (q (w 0x2bc244ec5e90e6e 0x7bc44e8af5110a 0x27e456b8980910b 0x7bc1928884913b) (w 0x8f44cd41ef913a 0x34bc12d8bfa910b 0x96e2f48ae5110a 0x22840fc8c4513d1))) (q (q (w 0x96c4fc89b71326 0x12cc20987e703de 0x29da0f7c0b71112 0x207c2e085bf064a) (w 0x25fc38985a30cbe 0x96e2f48e771306 0x96c209cabb1351 0xf14308860b0c0a)) (q (w 0x3bec1df47e78966 0x1a4c36c905b0882 0xca45e182a519b2 0x134c4d4881f8636) (w 0x181412d87e7134e 0x7bc1e286110c16 0x2dc44485e90966 0x25dc3068d8483df)))))) (q (q (q (q (q (w 0x260430689f284b7 0x2dc12d88888fcf 0x6e40ff425b83de 0x48402641ff870a) (w 0x66408a8a7c809b 0x1a9c229892d00b2 0x15dc151828f12be 0xedc0ee88fd009a)) (q (w 0x1e8c3dd87b909a6 0x2a3c5bc404d8102 0x284c0b588990ed6 0x3cc099811501b2) (w 0x32442c713093e 0x221438981ff009a 0x25142d1849f0a6e 0x17a43dd89a3106e))) (q (q (w 0x1d6c6098d87133a 0x1e8c4d7898b0f72 0x33ec43582dc809b 0x1ffa0ffd0030bd2) (w 0x7fc159886b9786 0x34bc8018081165e 0x2dc259804d0e2e 0x96c0f787a30f72)) (q (w 0x251a026c8890bd2 0x26cc4df898d106e 0x2f0c10e80811372 0xd5c18d832b064a) (w 0x96c4d3804d0652 0x1eec3dc88890bd2 0x160a026c1ef0f46 0x182c6c241ff9162)))) (q (q (q (w 0x222405b81ef009a 0x7be040886a809b 0x96e5888a5121d5 0x25e44c187e512fd) (w 0x361c00185e90826 0xc2fd85f30bda 0x104e026875b016e 0x20de3ff82750da5)) (q (w 0x2adc0408cd90cbe 0x25044a9805d129e 0x176195831b0eb6 0x14dc5bf8a9111a5) (w 0x21ae00185e9093e 0x25e44bf905312f9 0x1b4c32f89dc910b 0x2043ff82750b52))) (q (q (w 0x21ac442899d0b53 0x283400185e91bae 0x174001831b19b2 0x17ec2f484130b96) (w 0x2dc00185ed0be6 0x2b644c4486b809a 0x197c4d2488592fe 0x22263ff82750da6)) (q (w 0x2260ae8089010d 0x204803892f12c2 0x28ac504888900f6 0x2dfc44a888b1006) (w 0xc2f685e9093e 0x26fa0aec25701da 0x1d3c0ae85a9047a 0x17ec2f48dd7110a))))) (q (q (q (q (w 0x33644d480030bda 0x17cc195831b0606 0x104c435805d0006 0x17b42f985fb0bd2) (w 0x17602680b70006 0x20466c8ab7106d 0x26344ba89951332 0xc9418d875b00ba)) (q (w 0x17cc2fd85e90826 0x13405b80030bda 0x2dc00185f31b0e 0xa02ec04d0eb6) (w 0x17405b815d8bf2 0x203c2f1404d809a 0xca41a18c6e80bb 0x18a43f240b799b2))) (q (q (w 0x13be53184ee8827 0x16a64f585f313d1 0x28f23f2c257067d 0x2c14369480f8ac2) (w 0x21ae6e58dd6906f 0x344a016c1b70059 0x2216392822f1786 0x1e72444c37d16e9)) (q (w 0x1bc443479d88ea 0x221e333822e80df 0x1702143c5f1050d 0x1bdc78f908f0492) (w 0x1ec432f87130dea 0x184c74848958c4e 0x22865128eb6913b 0x234e3b886fd211d)))) (q (q (q (w 0x269a15fc041057d 0x23f633b86791d46 0x16524bac05f1789 0x68416349939486) (w 0x266607f8be8858f 0xe14098802b0b89 0x13e40a74a2580ee 0x2c413d8a4a947b)) (q (w 0xa469c4a4b816a 0x29de2b28fe894e3 0x3642548c723153d 0x18a45694a9f8e52) (w 0x2b4e2f88f509577 0x3faa11bc2371b15 0x1c3c2dd4ad78be6 0x2b6630490a48b77))) (q (q (w 0x1cda572c5eb1f21 0x18940f747378f5a 0x2bc62ae90c083df 0x25da3fcc7af0ff1) (w 0x2c05947eb8fd6 0x18563d186148167 0xb22edc2a50bb5 0x9cc525402d8e36)) (q (w 0x7c61a481f084e7 0x2a0a525c5f52185 0x17ac4504a838bea 0x2c166818fec9143) (w 0x3e638b832f01f1 0x147416e87070995 0x43e197810f0e2e 0x1dd41288ab30ce1))))))))) (q (q (q (q (q (q (q (q (w 0x1d042db8ec1071e 0x1dc437c84c7083e 0x1c2c62886f50a1e 0x17bc7ec45b78f66) (w 0x2dd601c911e8f67 0x300a5bcc36b2159 0x101c0594be9861e 0x3ce079854e8167)) (q (w 0x2820f8c7ad03e1 0x40415840a18bfe 0x1845af42b1865e 0x17f44f9454f88c6) (w 0x1d544434bfb8c1e 0x1e92443c7750eee 0x1dca3d2c7530a06 0xd2c6484c03985a))) (q (q (w 0x31be11f86b6985b 0x33ee7c68f950d11 0x183c1e9854f07b1 0x344e69e8aac8a9f) (w 0x63a694c34d0325 0x3d8c1f84d2f828a 0x119c4a94d398272 0x1c5c18e8c769a7b)) (q (w 0x353e1389062863b 0x26326c5c0710261 0x25426c8c94701da 0x21dc6244dcb81da) (w 0x37fe45e89789893 0x38e62f985fb1305 0x22f46ff860512fd 0x7ec7458c0a92ff)))) (q (q (q (w 0xf7c20a838c9817 0x2274124908e87bf 0xedc0064dff8b46 0xc645c388849ca3) (w 0x2e1e2e684d4910b 0x3a2e30285ed136d 0x3a2c4da85f913d1 0x3d7c839905a9d17)) (q (w 0x16a2746c22d0d26 0x17fc4a945a9988a 0x17cc4db4c45929e 0x288c2dc4e8f9372) (w 0x406a2dcc1a715da 0xdc0eb4e9195da 0x3a4e3a988f283af 0x29aa74bc51d1da5))) (q (q (w 0x23845234e9b816e 0x3362470c7150ea2 0x1f9618191430fca 0x10b46cb86df16dd) (w 0x3a8e6b387f69b2f 0x4442748c6071d21 0x2b40c94ead834a 0x168c30b8a269d67)) (q (w 0x416412681c89da7 0x9ac1174ee3842e 0x3d4e23f83f89ea3 0x2c82416c7b51059) (w 0x13c27aec5a30372 0x13c62a084a50e96 0x3d86182830b162d 0x3a6c6a185191ff9))))) (q (q (q (q (w 0x1c544d7833d0e4a 0xab41644d4392be 0x2ffe07d8bfe9ecf 0x209a7b4c621168d) (w 0x182c35a4827a032 0x3dde1c384089ee3 0x36927c6c3651149 0x136c5518a3b086a)) (q (w 0x21864308378886b 0x369681784671c99 0x2a8c26b82651435 0x10d65158a51086a) (w 0x15d620184050ae9 0x39362a084a509ad 0x129421a82bf09a9 0x435215fca2b0a82))) (q (q (w 0x118c35e86bb0ca6 0x28ea21acbd12292 0x3c2208cc7cf0232 0x29c06146538a5a) (w 0x3e563dd8a1c9f23 0x4dc03589770fca 0xcc39889030fc6 0x3842878715001a)) (q (w 0x1f964d5810701ee 0x1eec2688fbb1eed 0x33342558e350a1e 0x3e52268c98b0fca) (w 0x28ac52082c90606 0x1cc448188f70fc6 0x1c5407086531356 0x26aa3f2c1150a1e)))) (q (q (q (w 0x135c51588f70e62 0x1f94666849d0ca6 0x262c26881150a1e 0x16f478a44d19346) (w 0x1e943b88f470c32 0x33642be87530956 0x1eec7848f951f76 0x143c4bb87150fd6)) (q (w 0x134c26889a319da 0x3eec4408e4689a3 0x1edc2878abd0b36 0x431a268c4d10b7b) (w 0x1ede0d38653983e 0x38dc3b889dd0c8e 0x22940708cf68fcb 0x2d7a3f5c7150b72))) (q (q (w 0xda415f90611ace 0xb3c37382af002e 0x23e40d390c7114a 0x28ac48187e3104a) (w 0xafe308873111ee 0x1ddc3aa866709dd 0x13444d144ef8eea 0x2af63908e6089a3)) (q (w 0x1344cf44d189a2 0x307e389889c96bf 0x336267bc4d116bd 0x38d61b0836304e2) (w 0x391e37c86fb1d01 0x35a22ddc5bb0e81 0x131a740c2cf055e 0x1c542838f958956)))))) (q (q (q (q (q (w 0x1ce605b87389f33 0x15a45358acb0f2d 0x199438a8409201a 0x1612565c3491dbe) (w 0x360a74cc76f1d32 0x131c4d2864706ca 0x22dc74c8f43148e 0x1ccc47c89011446)) (q (w 0x2c5481c4f438e2a 0x1be47a14f9b8bd2 0xd0c6eb869720ae 0x3d0e194831b19b2) (w 0x191c7d1c1a71af1 0x3d0c78f8d5d134a 0x8f45ae89770bf6 0x257c4a28539032e))) (q (q (w 0x269c74f87510e2a 0x20459c4e9f9596 0x62c22885729e87 0x184c6ff4573831e) (w 0x14742774dff8cbe 0x2cc8384faf8e2a 0x1bd437e84430882 0xd1433387730dae)) (q (w 0x3ec6348835f14c6 0x2f0c369865f1dc5 0x3842dc4ee38c3e 0x3f266eb83609f73) (w 0x32a2565cacb1351 0x37f2654c49d0dc6 0x1d4478f898b03f2 0x7e41a1854283f3)))) (q (q (q (w 0x29ac6ae85070cce 0x15fc38a84d30c66 0x8a4115834e83f3 0xca41a190568a87) (w 0x37f6236893494d7 0x1dc47608e05098d 0x3a9c3b94e058e2a 0x3a9c18d8fc89d4f)) (q (w 0x200c0444ea78dea 0x91449688bb01c2 0x9e41c7847d1d32 0x3364673815904ae) (w 0x10ac181876f06a2 0x381428c88810812 0x25140cb8ab30dea 0x56673086f9181e))) (q (q (w 0xd463b986c906c5 0x2594753895f02b2 0x1bd43a0871509a6 0x2c40c541599cc2) (w 0x295c0068a6319b2 0xd44194831b029a 0x564673838f1efa 0x22046078e050a32)) (q (w 0x1d0437a86f9112a 0x2c638a8e611566 0x1dca0acc2590519 0x147476c43518606) (w 0x1d4c7bb46c98e2a 0x277a01dce370076 0x278c4be89dd1f46 0x1bfc3f24895931e))))) (q (q (q (q (w 0x240c3f187150fd6 0x228a3f2c8f91446 0x191c267898f86ca 0xc0c3ba87770dfe) (w 0x288c2dc80e10fca 0x131a3f2c71511f2 0x3843d04ab38dfe 0x133a3d0c715099e)) (q (w 0x1a62702c5c72196 0x1a6618d8cd91bae 0xb7274cc5551d95 0x33644434ea78212) (w 0x3b061a48ede910f 0x213418c8f2b045d 0x18ac32f86fd0eaa 0xa947958cd88633))) (q (q (w 0x143c5218f08909b 0x1022521cf490cd6 0x1c542cd87a51e42 0x19c7c847a58a1e) (w 0x125407b8d15001a 0x132c538831b19b2 0x1b248168fc31d7e 0x1d4c2558f990eea)) (q (w 0x166c79087150812 0x143c7dd4a718a1e 0x3a3e7ba8e8e9db3 0x1e962878fbb0f49) (w 0x2fec4dc85f7136d 0x25e42fa89809373 0x35824bcc9b91306 0x431c6bc8369213a)))) (q (q (q (w 0x167c30281a715a6 0x11e42b0859886d3 0x2fee14b8cd89373 0x1c5439c8e9f12f9) (w 0x1ce474f89de9ac3 0x35ec7e74d798e2a 0x1ecc5a88a0704c6 0xab400b8d690f9e)) (q (w 0x431c16786e701a2 0x10443238d5d0606 0x69c0e88ad30b62 0x1f8c3be804d0b3e) (w 0x28ac47c8a231206 0x34639788f71622 0x35e40688e9f13b9 0x1ce473b8b5d1ac2))) (q (q (w 0x2b2c0fc40d18e2a 0x1aac06889a303f3 0x2b2e1958fae81a3 0x1b9c252868306d1) (w 0x26743d9ca070f66 0x1aac3ad89af0a6e 0x2c4451589030fc6 0x1cc447c8a2311ee)) (q (w 0x161a6b0cb5d12ee 0x2b3c3644d69832e 0x368c8a1894506be 0x1aac7c38d690d93) (w 0x26bc269896512be 0x240445b88f714a2 0x2b3e5ae899d0e62 0x10242348da31f61))))))) (q (q (q (q (q (q (w 0x13bc28385190b06 0x2b2c4d382bf0606 0x240445b86ab0e2a 0x2d74398897702e2) (w 0x35844ce89af0a6e 0x440c1b442bf959e 0x10441b785410802 0x22547aa81d10f66)) (q (w 0x279c67b842b13be 0x2c044d987e5201a 0x1cac3ad82bf12fa 0x1f8c15c80d10d56) (w 0x28ac47c8a231206 0x2d7439888f71622 0x33f44c540d1934a 0x38aa068c0d103a3))) (q (q (w 0xafe2658131095a 0x291c18186470ca5 0x1d440d387150eea 0x1c5439c8e9e86d3) (w 0x13be3038e1886df 0x26ba1b7c36f135d 0xdbe355836f03f2 0x26bc0fcc6ab03f1)) (q (w 0x41bc15f46538572 0x327408a8715057f 0x1c542dc80e11952 0x1ce60d38a230c0e) (w 0x1b243d9c19712bd 0x147480380bd0d56 0x23dc52888f90e72 0x14dc27786070e5a)))) (q (q (q (w 0x1ce680688868d93 0x1f406480ad0156 0x66c6d1892d091e 0x2b2c3558715128a) (w 0x2d74364853709de 0x41bc52b82be89df 0x25dc27781d0857f 0x268c4d280d106de)) (q (w 0x40c28e82be81a3 0x2ab46ff8e9e83a3 0xafe4d7865f0e2a 0x194c15f81f91335) (w 0x162c60c900683f3 0x115c223847d0886 0x1e847bb8e970d32 0x240445b89030fc6))) (q (q (w 0x1d4c3aa86ff0cbe 0x1d0c3c183351586 0x1cd447b8a511c6e 0x1b2a15fc1f90a6e) (w 0xd9436b898d121e 0x234c7028dd70c52 0x1c5419283291bfe 0x1bfc37e8ac30cbe)) (q (w 0x19dc15f8e370eaa 0x14dc71b87430efe 0x2e4c47b8a5103f2 0x403215fc7351202) (w 0x21ac36b436f8d32 0x3c7c3a1877f0cee 0x14dc1b7c65f06de 0x31c127801c88fb))))) (q (q (q (q (w 0x160c22b836e818f 0x240452888b7057e 0x7e429b873511ee 0xca4192908e857f) (w 0x197c71b8ac30dfa 0x160c22b847c86df 0x23dc4808a51116e 0x17a41b785370e62)) (q (w 0x34438a81f9057e 0xafe1928cec83f3 0x1cac15f447d92ee 0x33b44bb44ef92ee) (w 0x3c7c3808ea70ca7 0x7e4395871509de 0x2692068c9a301a2 0xc0c3db89f106d2))) (q (q (w 0x23e451189030fc6 0x262c3238af50e6a 0x34546fd41f992ee 0x65c494895b06d3) (w 0xc6c66c89410336 0xda44ae44ef8656 0x250c0cd81971256 0xda6195831b19b2)) (q (w 0x1a6618187b71349 0x23e451189030fc6 0x7f2364caf50e6a 0xa2475b820503ae) (w 0x68e6a588310346 0x20740d18dfb12b9 0x345469588390802 0xc6c66c892b04ae)))) (q (q (q (w 0x1b244ca89911732 0x20942c58d9712ee 0x22dc47c8a231206 0x106420586471202) (w 0x28ac1288671084e 0x2bd439a88f714a2 0xda20d1c1f90a6e 0x109c0d184ef0d32)) (q (w 0x191c12886710832 0x23e451189030fc6 0x266a0d1caf50e6a 0x75e4f889890fd6) (w 0x177c2ee81df077d 0x26040efcd410c8a 0x260c2048c4b19b2 0x1ab44f541f989a6))) (q (q (w 0x23e418186c90fd6 0x240445b85370b16 0x26921b4caf50e6a 0x3362277c3030fd6) (w 0x13bc2048b6b03be 0x14dc3bf867703f2 0x1bfc3a1875303ae 0x291c3b886f50dfa)) (q (w 0x1cac38a84d30346 0x23dc52888f90606 0x3441928af50e6a 0x3454057801c8347) (w 0x7e6494845703bf 0x1a662018b990b16 0x110423b86450bb9 0x191668a80af003a)))))) (q (q (q (q (q (w 0x250434c819b1252 0x3a5c1948cd91302 0x23dc52889831896 0x14dc2018901116e) (w 0x33640ef892a8d33 0x115c2368e970652 0x22dc1b4858b132a 0x1dfc33b86991202)) (q (w 0x75c47b8a510a6e 0x1da418188f90dfe 0x1bf43a187550ea2 0x1c5420188f30dea) (w 0xda63958af50e6a 0x250c0cd86451255 0x2dac74b832919b2 0x19dc34c836909de))) (q (q (w 0x1cac0eb85370efe 0x23dc52888f90606 0x1bf437a8af50e6a 0x1d443aa87430dfe) (w 0x1c5420188f30ed2 0x68e06881a3064a 0x15c42c3819712b5 0xd1c34f87970a5a)) (q (w 0x160c0cd81f883af 0x33640eb897b0b0e 0x40344a0831b0652 0x75e28c851d09a6) (w 0x33641a1869f0f2d 0x95c80f41f98652 0x431c66c86e5055a 0x27c44cd89ff034e)))) (q (q (q (w 0x14bc181840903f2 0x1f8c29685370a6a 0x1cd447c8a231206 0x401c68a801c86d3) (w 0xc6c0fc857108a2 0x3a475144518652 0xb3c37382af1482 0x25640d390c7032e)) (q (w 0x102422889f11336 0x240c3f188250606 0x114639a88f71456 0x5c6b381770fed) (w 0x1b9c5f682af1482 0x22940d390c7059e 0xc6c0ef8cd889df 0x11b449581df8652))) (q (q (w 0x37f2322c457132a 0x191427789eb03be 0x160c22b84510812 0x209418183690b0e) (w 0x28ac47c89030fc6 0x240445b88f714a2 0x14640eb83250e6a 0x22dc0d1851d0a0e)) (q (w 0x34457a87351202 0x75e3958cec8347 0x11f40d1436992ee 0x1c5488741a38e56) (w 0x1c543a88c0288a3 0x24f457d897288fb 0x27fc4ac846d032e 0x11f62c3858308fa))))) (q (q (q (q (w 0x1f541ba80e31a79 0x419c2008d6710be 0x16c42da840d0dc6 0x288c0d38e911146) (w 0x25741bac52f0a6a 0x91c6a2853912d2 0x13455686470ce2 0x28ac481882511f2)) (q (w 0x13be57a872d11ee 0x25942368afb1279 0x13be26984ef13fe 0x2ab4338833d20b9) (w 0x24f419e80cc8b6b 0x3f7c2da89590336 0xda429c8af509de 0x1cb448088b708fa))) (q (q (w 0x114428c851d0e2a 0x33667e8af512ee 0x55c2c383750b19 0x20945ae87b71d22) (w 0x23e451189030fc6 0x240445b88f71456 0x294489543698e5a 0x14dc57a872d11ee)) (q (w 0x3440d180cd0e2a 0x1034742899486eb 0x286c2d885af034e 0x1194742440d94a2) (w 0x19c4118840d13d6 0x1d0c36e87730c8e 0x29443c18d191436 0x22dc2c188930a6e)))) (q (q (q (w 0x23e447b89011446 0x146467e85370e5a 0x25dc57a871506ea 0x33606881a3019a) (w 0x2fca0d1c0d11351 0x26741a18381186e 0x2f5c38a86b70cee 0x191c4708da511fe)) (q (w 0x8c63068735148e 0x24b44ce906f1c45 0x291c33588e106eb 0x3694118815104fe) (w 0x22dc2c5846d08ae 0x450c30687351202 0x99c3cb4231935e 0x103630686b50cee))) (q (q (w 0x1a94228cd15018d 0x350c496831b0f2e 0x103422b846d067a 0x183439a88ff17ae) (w 0x19ac29681510a72 0x450c4d78a470c8e 0x68c39582bf0462 0x8c606880cd12ee)) (q (w 0x14b4206c1f90811 0x1cd448088b70b0e 0x2b4228447d8c1a 0x2594204893d0636) (w 0x163422b846d08fa 0x1cd448088b70b0e 0x146415f860d09a6 0x68c118851d0a0e)))))))) (q (q (q (q (q (q (w 0xdd2118c72b12ee 0x160c22b84671a46 0xcac8a188e10336 0xcf41d443758636) (w 0xdd429685390b02 0x240445b8a470c8e 0x183439a88ff17ae 0xdd64d78a470cd6)) (q (w 0x15c481981df124d 0x146428e845703f2 0x10342968583201a 0x141c269819b032e) (w 0x240445b91430a32 0x30620fcc60d0e6a 0x2ac0ef83450886 0x66c0cb893d12e6))) (q (q (w 0x2564204831b19b2 0x1474283851903f2 0x68c11880cd06ea 0x1cac4bb82bf12ee) (w 0x77e03e83f08347 0x68e06681a308a9 0x26ba0fcc46707d1 0xbc419d41a38346)) (q (w 0x1cc2118ce6d1896 0xbc629b82bf9c3e 0xc944bb872b19da 0xdd60cb9142868b) (w 0x160c4ce845721e5 0x24b469180ab2172 0x257c8a185370336 0x26a41ba8cd90636)))) (q (q (q (w 0xd143988901116e 0xc9467680d10346 0x2a0a1a2c9770e56 0x68a1d4ca4b0dbe) (w 0x387c39a42f185e2 0x11b41458de687d3 0xacc3b98c330c8e 0x1c540eb8ea70e02)) (q (w 0x25dc4d4860d0a6e 0xd140d180d105e2 0x1c54559877483af 0x3b7424e8b6e85e3) (w 0x2b41f88163072a 0x24b44af840d80fa 0x102422b846d032e 0x147428c8583128a))) (q (q (w 0x26741c08f9905e2 0x28ac45b90b90a6e 0xbc639888f71202 0x102449583810819) (w 0x26a2206c98d12ba 0x68c06680d105e2 0xb8a066c1d7068a 0x2d744bb8ced1582)) (q (w 0x336395804d019a 0x268a0d1cba507e1 0x1bfc60740cd819a 0x14740818fb71dc2) (w 0x16c0fc41d78656 0x28ec08b811883f3 0x15fc3dc80cc822f 0xbc619290768233))))) (q (q (q (q (w 0x2bd41f443459316 0x4644d444518232 0x431c74088a488ab 0x20ec3fd447d834e) (w 0x1b9c1578a410236 0x55c0a990550dc2 0x2dec102803708fa 0xda423284670d66)) (q (w 0x1f8c41281a70b06 0x23dc51588f91206 0x54439a8901116e 0x2d3c480411b832e) (w 0xda6084898a82a7 0x25dc026811b0689 0x1154228811915ea 0x14dc7c4411b934a))) (q (q (w 0x15fc066811b068b 0x4640eb89448237 0x11942c141198236 0x39b412f82308237) (w 0x21ba0ebca5104b6 0x1dac1c08f0f20de 0x41e2118c5a30b7e 0x114626a84d70082)) (q (w 0x321a2c34507d1 0x1f473483e9a112 0x25944df893d1e32 0x40c264447d8f46) (w 0x15fc1a280cc89df 0x1f9c1c08230868b 0x8c62f487151816 0x25dc1a285fb0f72)))) (q (q (q (w 0xd1608c857f019a 0x171c2e185a30c85 0x8141b28647033e 0xa2c0318cf10d7a) (w 0x43e46c245af878a 0x33439a8901116e 0x3343d18daf0afe 0x11dc20445b58afe)) (q (w 0x303234cc4830c8b 0xe5400684db020e 0x3e6434c83f11cd2 0x25cc1c08f1900fa) (w 0x1a663d189bf127a 0x13c419a813b0ae5 0x117422884ed1a32 0x4542bf84d30b06))) (q (q (w 0x3d8416444d789ae 0x3842c18457081a 0x133445c883904ca 0x286c3bf8eaf1a82) (w 0x1b7c24e84a51d4a 0x3e6408d87150dce 0x3ed40eb440d8702 0x28ac33c8a092046)) (q (w 0x77c49341d794a2 0x75c2c184d708ae 0xe0420684d5072a 0x2c0c08d8699133a) (w 0x22dc52889030fc6 0x28ac2da84551202 0x1e8c08c873511ee 0x65c0cd857f019a)))))) (q (q (q (q (q (w 0x14dc23e411b868a 0x464269819b0236 0x15fc06685b5068a 0xe0428e84ee8237) (w 0x25120ebc9bf12b2 0x77e1c084c90206 0x25445b786df1895 0xfe41f88617072a)) (q (w 0x36ac806807d08ee 0x28ac3ad81df0a3a 0x160a0efc38114a2 0x22dc4ce81df08da) (w 0x1cd447b84551202 0x3343d1811b03ae 0x14dc08c85b50afe 0x3343d1811b03ae))) (q (q (w 0x46e2da81190afe 0x3343dc8e390461 0x33608c811b0afe 0x26a423381530e59) (w 0x1cac32980cc8233 0x65c4b940cd85e2 0x1d3c4af411b92b2 0x75e19c878482a7)) (q (w 0x3241b18cf506c1 0x54a0efc2a300f6 0x3c74803415386ea 0x295a0a9c74f02a6) (w 0x226c4af8137020e 0x25144ce81970102 0x74638a81d08463 0x43e20a9c7b902a5)))) (q (q (q (w 0x262a178c901116e 0x2cec0a943459fee 0xfe20a9c7b9054a 0xdd61c080810c62) (w 0x115c3dc81df1259 0x22dc2c589a908d2 0x3343968e591202 0x10340a980cc881b)) (q (w 0x103687c89a882a7 0x8c208cc1530231 0x38644ce889b0206 0xde208cc0cd0232) (w 0x54e1ed83d30026 0x1d3a118c52b0e69 0x3344d7895f0f46 0x46608c85390a6e))) (q (q (w 0x289a1bcc7031111 0x9d445644558c62 0xe040408b3907ea 0x17a481c899d1f36) (w 0xa943dc85f90b96 0x4645058119019a 0x220418c8dd488fb 0x30e440f8f1f1586)) (q (w 0xc663dc85e9078a 0x2043ce8f5f0e71 0x1ee44d38319133a 0x17a438a84d3054a) (w 0x26a418cc0cd0232 0x39441fa44d788fa 0x3d740408f190702 0x182c4d38c13133a))))) (q (w 0x4642f480cd09ae 0x2672066c47d0632 0x350208cc9a90c16 0xfd4220840906f2) (w 0x1c5404083751f32 0x16a474783198702 0x17e44df43798bd2 0x47d93f2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,220453289377796),(10,15099961385),(13,126033025614159698469126149),(14,62871669684270893469147278),(22,70126147101307335890870441),(26,113945095813304383760269319),(29,633901773564567414846898421929),(30,1153054010859135145),(31,1085493417432424617),(38,16979255381),(39,113260906135695),(41,1368199),(46,628947897750361596845895303334),(50,574468258824028433212132106404),(55,69823878752916079658573959),(57,923348437818286213),(67,5760397469055007308873330329813009),(68,5760397464218787458530354980356113),(69,140753663131807),(75,544759511306613043529272934533),(80,6678387956155306352741),(81,140754602598569),(88,42540448223629559860172947511835369559),(89,999912927401312391),(91,140204712976573),(92,67102983763327300746215558),(95,13208620918393929523301),(96,61151911480016112704235382378603331625),(99,62871669742819887648219278),(102,1139527811834060887),(104,633901773564544892997450276951),(106,83023128215684),(107,108312298430598),(110,116010960257179),(114,140754602557597),(120,92919404068999),(121,999920074226901139),(124,139100368904339),(126,959376683940782227),(133,815244451958202516),(135,139102516584605),(136,959382182841196677),(139,119998505593084561550729220),(140,131954818097257),(141,9371657643955940237345),(148,999917328266420359),(158,1013430327111630998),(159,2576175538829796645141711352627231),(169,6653432566578965862614287772098630),(170,844307751627136604152753627156),(172,4132331908230315040784),(173,32644834507279763442909257),(174,544992185599828041),(177,8154397711225463095432),(178,1085494518890438791),(190,9482766000939929952343),(191,125906229543069),(192,76472675419213486240227473),(209,65894131933376791251583111),(212,107598235323386772274356229),(214,85767611654165),(215,17249067120),(230,98966516178965),(232,1139527817203277981),(233,1157518019946799189),(234,2140029502325107515398),(235,14093884489946221633567),(236,792729753027379335),(239,1153060606787788945),(245,886398317425758372751909134373),(246,14020088513050473963580),(247,1040442027324833961),(248,9408947495606255083677),(250,178676679950412),(251,30226466255621554296102916),(252,99139185842619912226086985),(253,1080973869852729385),(255,228704928907344),(272,140754602500253),(274,174830805049374),(275,220455974060076),(280,194071923327032),(283,37480832969660160073408558),(284,4575076290594685100060),(286,17114833065),(290,1121513419298078868),(301,124826276857169123925016614),(304,140202833420445),(307,140204712960191),(313,609136323133382041685091147919),(320,103365100077108),(322,139103321890985),(323,13134568225872583925796),(326,4132331908230449299472),(344,139104798285981),(351,544988887534469152),(355,93089501971846011145265193),(361,314470925933248783541657018376),(363,108202919607636519171989542),(364,103366241058964),(369,140754468380820),(371,886453928013460644046087454743),(373,59243416400319521383055493),(374,114859316620722119209558052),(376,1697919188435976265),(377,126035017979635242799374362),(379,981888634763567250),(382,9076897086833086128283),(383,314474552673922235021151223861),(393,9408839379524156366998),(394,140750106230943),(396,9335097462318960287913),(398,1139536062601142440),(399,139100905914525),(406,9408965504507206557855),(408,4686022487209387999264),(414,12818825246),(415,6247130727656345772873487743090694),(417,17114325164),(418,14295572532),(421,136904834842696),(424,9445872513900345131069),(436,14295408692),(439,633901773675301929082827800744),(440,77380661434362020241383646),(442,1031441426616492201),(444,76473413563725699510902889),(447,1040453574142902404),(468,4685981958111276752969),(471,9408884439714182586569),(483,1040457421158785193),(484,3136185199805092503558),(490,17248821368),(495,954878033323925636),(500,117107787366534),(502,1148553161084838065),(503,75566903486297736943493277),(511,77380661420849020725223623),(512,224306412503116),(518,1585399016740077641),(521,9445872508951535886524),(538,65804250032558405493673299354816299049),(539,68629144009654251201440942259461283910),(542,1121531563521679529),(543,15237582624165011775561),(552,6936836652629963069301345479131208),(554,8449626716386238996644),(568,33853465129440271045066768),(574,9371981927318366920809),(580,8892253978219175354504),(584,77380144857966263972266129),(588,1080987069898621072),(589,136904834941028),(604,99136086609449551411879953),(606,16980582526),(607,1932090974889607188),(612,120960574849172),(616,76776124638478873618284631),(625,122060220711062),(628,1013428127551529110),(631,120960574849181),(637,837764648178663557),(655,9445881522749001294014),(658,1135030266232471708),(673,139650795937950),(676,79172421296209),(679,54500639962319547246204854383296004102),(680,38084668604606074516504606),(689,1153061707440586911),(698,1008928926440464542),(699,1071984270166769830),(701,125906229469331),(713,1013431976714674377),(715,15385147559110341443610),(720,815244450481340432),(723,103915728478365),(724,1080990369707925609),(727,2256078901934101117197751661816311056173850317216022863889),(729,761165517469425716),(731,139104932864213),(732,69291202203611429338598358900841717780),(733,1153058408100176040),(734,139104395993301),(737,1062977070777794724),(740,111225344837137533896097839),(744,1711436583045472316),(749,9408965514403348095145),(752,122060220211335),(754,1148557009711145141),(778,140204713083037),(781,139104932864181),(793,16980090932),(802,981899631423725713),(805,34156176249234388490338350),(813,74357830281905344559308966),(818,9445881522748665798861),(835,1153024870042558621),(837,1031434827734524040),(838,140750106206367),(849,4706083592785844875715963922743428),(860,13208364209916567396390),(865,70126110207819738898407560),(866,135802303709236),(869,12102005421855090458692),(884,1878068121400131634),(900,14020088513050473570349),(923,1148557009375527143),(927,9187550532977523703905),(928,17181909224),(935,140754468282527),(946,9003096605238333579460),(955,1153060608667254972),(957,134152566751389),(963,1153054010859307215),(971,1153061708313116862),(972,7896021713497137275014),(978,9445872508401713160405),(979,140204444647649),(985,86867928424477),(990,136905372737705),(995,213856219611140),(996,8191210140077953040531),(997,216055242866692),(998,140754200477748),(999,218254266122244),(1000,213858904293420),(1001,222652312633348),(1003,15385071003414905397316),(1004,216057927548972),(1005,15385147540416294723604),(1006,314474553079800153585719427120),(1007,24764162152),(1008,1391681010038964244),(1009,3547445),(1011,8855473075661977755750),(1012,140753663074477),(1014,837765749301084295),(1015,1918587496001439842308),(1016,596741507091464576815783280772),(1017,27203967239142594794635270),(1018,14093884496544566591535),(1020,1148541612655550612),(1022,9261364533069014925476),(1023,1044937379474096264),(1024,3514653),(1025,3547421),(1026,139104932995241),(1028,3318049),(1029,3350817),(1030,1013432526336262303),(1031,9445746389467654250646),(1032,4686035998005988155421),(1033,93091309770781282659614765),(1034,4021664959535279095836),(1035,9408965512751395758175),(1037,3252519),(1040,14093884498192089202719),(1041,113945095673674101466365960),(1042,3547433),(1043,69791933985249925317984317072556285966),(1044,4949482416688578056022604863799428),(1045,217707194990636),(1046,1139547611298848937),(1047,1153054010859249871),(1048,224854020571180),(1049,213861052039244),(1050,216060075294796),(1051,633901773564598946642567602352),(1052,222657145061452),(1054,15385134048311459332122),(1056,9371846778646742966353),(1057,1026930671908069381),(1060,31131979875570177766735876),(1061,218259904036963),(1062,633901773564598946640956989609),(1063,13614260143428863828028),(1064,4575067281746162974748),(1065,1013429776953229457),(1066,108203546882508916916019270),(1069,139100368961693),(1070,1153060604975915181),(1071,3252549),(1072,14315123807345938309124),(1073,3252551),(1074,3318085),(1077,9445872508951535780017),(1078,3318097),(1080,2576145825548512370900123770863624),(1082,140750240473255),(1083,3481929),(1084,22079807592),(1085,136346421878869),(1086,3763586205431351590988),(1087,1153054010859249821),(1089,4464575988282216226838),(1090,348491517758056674844917771386238482727081),(1092,76473561146694288360972489),(1094,8560329696077853819015),(1095,4612068855185597153309),(1099,34155954870293305093668937),(1101,13490266260),(1102,9003096605238333579428),(1103,3514711),(1104,34156213174254881670037540),(1105,107598382910851808959569961),(1107,761195758334673028),(1108,11342594185),(1109,959377234770149510),(1115,3514721),(1116,117112082825397),(1118,1026930674324283433),(1119,6247130727656345772875136406437892),(1120,6247130727656345772875137815838726),(1121,73752887527039391577047177),(1123,128150748948012475185659933),(1124,3481957),(1125,125355601207437),(1126,20771479613851007436457157337637167124),(1128,108313439240333),(1130,136904768676053),(1131,1153054010859167901),(1138,14093884498192559104071),(1139,314473646385435442613838397520),(1141,4464621031974131597329),(1142,37783101318059662709833774),(1143,110511455912069),(1144,1860053722890649650),(1146,70126110063686956488917124),(1149,1148541614467727510),(1150,9187509942848597123169),(1154,1031423831812767891),(1155,520010609877152226476819235024447446745119),(1156,32946549349750620708782124),(1158,1153045214363574429),(1163,572025878461530172),(1164,11342700679),(1202,1144031963700273247),(1210,99136086609449551411879943),(1212,1080990367829262441),(1215,1026930677478531177),(1223,107601666449312979251273769),(1225,9445881507354093666508),(1227,1116974629257904180),(1228,990895282651799685),(1244,1153054010859184287),(1283,12618036868861838114889),(1284,12618036870511105556559),(1286,131956831363177),(1287,117658348609669),(1288,1720444885033271358),(1289,1540282755446382614),(1290,779213455781740692),(1291,14021056788619290386500),(1292,4612194980716322824228),(1294,1153060609204125884),(1295,13490077833),(1296,140202833838288),(1297,3416421),(1298,73753035317191153860919429),(1300,1148536116574019782),(1301,3383639),(1302,3416445),(1303,194072191909948),(1304,4612235516962065334352),(1305,4686036004055785652256),(1306,14093884498193834369086),(1307,1153061708313116883),(1308,1228933),(1310,1004404982089474194),(1311,136905708314793),(1312,1540282755446104086),(1313,9408979014206778679502),(1314,140202833862860),(1315,9445881522748330311893),(1316,186922815889428),(1318,140202162667679),(1319,12147925126),(1320,3383679),(1321,3137917),(1322,1148555360644874399),(1323,10671546500),(1324,110510986133639),(1325,37783433377478385121165392),(1326,141303955292256),(1327,9445872512251077689564),(1328,13490167941),(1329,12819202207),(1330,13208364209916567396422),(1331,210564597743672),(1332,4686036011203483385912),(1333,1148557009711145149),(1334,120960574963893),(1335,16711999717),(1336,77380587588827383965851854),(1337,140754200436967),(1338,141295700902008),(1339,1148538315932745878),(1340,1148505326489878670),(1341,140204712886453),(1342,3579091736498884837398),(1343,4686022494356415168544),(1344,140202833854684),(1346,140754200109225),(1347,99135754568056224505733137),(1348,9371972902526926135401),(1349,107598235323379625314820132),(1350,140745542008872),(1351,3416405),(1352,139104932864215),(1353,73753182891143743537709225),(1354,3579091736498885148704),(1355,9127903364),(1356,74357498236005668642955430),(1357,1932097572764778528),(1358,1040449725517078678),(1359,1071983720276877513),(1360,3449173),(1361,115465033918161135642271766),(1362,1153054008510218409),(1363,17180385341),(1364,29319919496390568237596692),(1365,9003024534998502449353),(1367,15385147569556574478372),(1368,38388006967746293205008422),(1370,999908529354784903),(1371,12483698857),(1372,990909029768831124),(1373,1085493418036633764),(1374,16980582631),(1375,900801844728102964),(1376,9999908916),(1377,9445872508951536042172),(1378,117660965912709),(1379,139104663568468),(1380,3320765255823988736044),(1382,140754200461527),(1384,968384434159108228),(1385,13134545706772720951337),(1386,8265145769249046364316),(1387,111225861422538290866479152),(1388,107598198429891477224464425),(1389,140754602557599),(1390,120960709206197),(1391,1153061704957296812),(1392,9187577558966287073376),(1393,1080989263015518249),(1394,107599010140683813456879657),(1395,121510330744989),(1396,1044947826982305928),(1397,105015844151461),(1398,3416373),(1399,139104395829405),(1400,127008694263967),(1401,140749636362385),(1403,3579051200253008281620),(1404,1531270607113969684),(1406,3514709),(1407,1085495064887853192),(1409,3449209),(1410,6896266878941976721396569221414916),(1411,7268562148430935687188),(1412,8302003219252859027591),(1413,1013431426489106636),(1414,123709890928846),(1415,1013428126947205270),(1416,3383655),(1417,1720444882952871998),(1418,77380587593335931865440432),(1419,222105241501740),(1420,17114800372),(1421,140754602598545),(1422,1144019321397502110),(1423,38388006967746293205024816),(1424,8560320698775009263749),(1425,9002993009801110864020),(1426,3579091735399373602836),(1427,633902378470248625024578281678),(1428,633902378211994207992644591822),(1429,115465033918169381509677135),(1430,22885113960),(1431,1044934630963486856),(1432,118207634522244),(1433,14429642884),(1434,12147990664),(1435,954846142989500446),(1437,140754468339869),(1438,3121529),(1439,959379434061930644),(1440,117107988676740),(1441,14295408774),(1442,13490110609),(1443,136905708339413),(1444,10537312390),(1445,1157562007659987028),(1446,10537205893),(1448,13208332683068834390054),(1449,11363568181163262910484),(1450,3449175),(1451,314473646385412919117069566022),(1452,3449161),(1453,9445881522749001547998),(1454,92367097372725),(1455,16980279383),(1456,99136086640987943144570948),(1457,623995533130310267332200071364),(1458,76171182140357687318487176),(1459,609139345669368582630597296297),(1460,4612235510913610252320),(1462,7708197100478707265419444872511524),(1463,12618144956902162448454),(1464,2793801),(1465,1139531116677685405),(1466,3689691127350883926025),(1467,210562987049040),(1468,3800484190580992712745),(1469,732891939054749636707565772838),(1470,208915733127276),(1471,1531270608053510173),(1472,107598124629397786098835497),(1473,140750240481341),(1474,131956697178221),(1475,103367253227169749989515346),(1476,4612235510914549776416),(1477,9445818464106941382829),(1478,4685909891720340357152),(1479,633901471333153050184327495884),(1480,140204578291884),(1481,3514697),(1482,105016045330589),(1483,140749300818077),(1485,127008023044168),(1486,9187541525778134745284),(1487,1531279404348096585),(1488,1153058410315186357),(1489,3121493),(1491,14021056788617746677780),(1492,4685909891720541683732),(1493,140750106255527),(1494,13909227868335211053076),(1495,631425591254555267487008948396),(1496,1153054010859290829),(1497,208924055150717),(1498,8855464086055177527368),(1499,8412616116498780954676),(1500,33854018585804027250196524),(1501,125357748035653),(1502,1711436586065436741),(1503,8892393620595224207441),(1504,99517815898244),(1505,1040433780048076967),(1506,99136086609449551411879944),(1507,8117414171977157157004),(1508,562996686692442132),(1509,4612235516961259929620),(1510,14021056788619290386452),(1511,139103322218702),(1512,217709342736460),(1513,12685058222),(1514,1878069769795043388),(1515,3481969),(1516,34156213156237183216386080),(1517,125355600846953),(1518,9408830389920510238877),(1519,70126184003803232857030790),(1520,126033652947593186630729748),(1521,38388006967746293204910118),(1522,9371972920119111884869),(1523,900799097895395409),(1524,15385147554160190070813),(1525,8855464075059792781364),(1527,77078245480485829578571935),(1528,186930197864530),(1530,12618144956902162473030),(1531,7822131125819473125460),(1532,108311694352518),(1533,139104395698353),(1534,108312969494662),(1535,8117526762517597233299),(1536,208915598377011),(1537,633901773896676373164203802812),(1538,1031445275242299525),(1539,15790975910037904859156),(1540,109411541598340),(1541,1080973873006977129),(1542,9933226007),(1543,139102516822173),(1544,4686035998005518393373),(1545,131956697145449),(1546,1711436586065731685),(1547,136905708339381),(1549,77077839584549018143350918),(1550,4686036004055785652304),(1551,9335137998565105508516),(1552,2190757759251544524219286053765156),(1553,1098996520874180756),(1554,9371972920119112179817),(1555,9445818464106941358256),(1556,8412616104406569263134),(1557,1026918033095172228),(1558,136904297971784),(1559,1026930674324349033),(1560,13208364209916567248966),(1562,140750240522385),(1564,125357748330601),(1565,9445872513349582291125),(1566,86869942198359),(1567,8412670170691841892436),(1568,140754602655889),(1569,99136086640974748669059080),(1570,8855464061865653248028),(1571,563017031751270456),(1572,128452537766629506290098193),(1573,14093884496544566927454),(1574,563016480854794300),(1575,572025880273813564),(1576,140754200477909),(1577,136905708282069),(1578,1148553161084879025),(1579,74357793311820262300000297),(1580,16712114228),(1581,9445813961054250926224),(1582,136905574064343),(1583,136904298913973),(1584,3121509),(1585,1607853794636169276),(1586,5172633493308612027649046307135638),(1587,9076811512392852299974),(1588,1108009218089869510),(1589,1148541612856877204),(1590,131952670613609),(1591,111225344864159680141066285),(1592,12685000861),(1593,4686035991410395021332),(1594,959377233696587923),(1595,9003038032051945513128),(1596,117112149426308),(1597,1062975419631083653),(1598,38387490413869084560539692),(1599,124825428261900238379884582),(1600,136905574113481),(1601,990909028157669508),(1602,118211795378312),(1603,1535775307192647702),(1604,3800421139085892173844),(1605,134152566751365),(1606,42540427933790804778730348264128422098),(1607,17114734773),(1608,16712007905),(1609,1032467684651535479699652378629),(1610,68010305438936717872816274),(1611,1153045214430601417),(1612,1153060607928934601),(1613,25703686248),(1615,9003056068993060732965),(1616,3449189),(1617,1112516666678870180),(1618,75564874335441879278280861),(1619,4686036011203080994878),(1621,103366240837765),(1622,9076843046387409870919),(1623,8117414171977157157012),(1624,4464580486933705588756),(1625,544992736160948244),(1626,8855464055267173736489),(1627,1035937873579024425),(1628,140753663148213),(1629,95668787273879),(1630,105014636109975),(1631,125732454658992389506015302),(1632,8855464099249048592480),(1633,8855473099851636269140),(1634,3800484194429417726025),(1635,140749300924575),(1636,9076843046387410083975),(1637,3449191),(1638,1139534415078768788),(1639,28723585128),(1640,118211795779765),(1641,124807187701924),(1642,41211057936378048911392574108870181030),(1643,1148555909729329329),(1644,16980091054),(1645,1135011022027219100),(1646,9076870068535266418886),(1647,9002970490149545255045),(1648,1098995421160833157),(1649,1135037413527888044),(1650,134154714497157),(1651,16577634437),(1652,136343267483689),(1653,8560325171035266678918),(1655,8892371100950437871782),(1657,6653194911105790318808796435390481),(1658,139101040255119),(1660,860283745827127432),(1661,2271904729128305565936462770585606),(1662,1153060608130064552),(1663,1026941673467609245),(1664,15385147566807795408932),(1665,3136320334185749331972),(1666,99136086640987943144554504),(1667,126037453485805520191922244),(1668,1080994217999442085),(1669,77380587620358628872519861),(1670,9076766473646993752159),(1671,136904567431337),(1672,140754200223957),(1673,77380661434362020106969276),(1674,12483698833),(1675,12617908287),(1676,1720444883154198590),(1677,9445881521099398504638),(1678,111225344864159682825683021),(1679,1130538760830238870),(1680,1585320401255530527),(1682,37480722248671019093557292),(1683,186923084324884),(1684,9408839372927086542990),(1685,1585336894333083680),(1686,7674750867053080666247),(1687,8191340761509711290518),(1688,1148540514956067020),(1689,11811676221),(1690,8191210140077483237511),(1691,140204712845471),(1692,8412710707491904209032),(1693,7674777890300112208007),(1695,1148536116574019785),(1696,1139527817807634633),(1699,13208440776058035019846),(1700,33853944789819433645621292),(1701,1720444882952609823),(1702,38388006967742993730805780),(1703,9408924972111030116527),(1704,66498779337645890406162580),(1705,968387732626989206),(1706,208915598377019),(1707,208915598368797),(1708,9408965508355497582782),(1709,1720444884831576111),(1710,1148557009576886460),(1711,968373434143703152),(1713,1148550408748531871),(1714,1040453574143418569),(1717,1108007568553975958),(1718,9408979023553701462238),(1719,9408979020803647135934),(1720,208915598286893),(1721,15385147564608570695757),(1722,13208337187768711176199),(1723,13208337187768912715823),(1726,9298163434072474353694),(1727,1085491219885859020),(1728,77380661380308928101482672),(1729,13134568226422474448964),(1731,17247993968),(1732,17531121683043431871643664),(1733,82473305383045),(1734,141295700902000),(1735,9445881516150925017278),(1736,7379508363184359145493),(1737,9003002018100078477460),(1738,122609975935006),(1740,114861087508177387602190381),(1741,940942028867007175288410374204),(1742,99135754568059523376398344),(1743,76473450488747290592059524),(1744,1040449725718405270),(1745,11879186448),(1746,36574175444404036694376480),(1747,1720444884026376251),(1748,623995532539951397781544075412),(1750,14021056788617746849869),(1752,33853944789827131569438764),(1753,33853944789827131569438781),(1754,9445818460806795624557),(1755,208915598630972),(1756,186923084324932),(1757,139103053660317),(1758,1148553161084747948),(1759,14056905430107817787460),(1760,1148550411634450633),(1761,8560329699926614810760),(1762,132505782591689),(1763,73752887671172173986431108),(1764,1035953266741813289),(1765,8486204891529061244949),(1766,4686035998008270094368),(1767,4686035998005988163615),(1768,1824027674583752780),(1769,1783495277937418316),(1771,16174760113),(1772,1130537659036631188),(1773,9076798001593969721415),(1774,126037194979186909125451844),(1775,126035128889807458127224900),(1776,15385071003414905503812),(1777,981902929958609095),(1778,1661881595122548768),(1779,279807093712985205292776423456),(1780,208915598770267),(1781,70126110207819738898301060),(1782,9187519004480523280552),(1783,8892375589155761168519),(1784,1044949476249747589),(1785,70126110207823587592184006),(1786,3579091735399373209620),(1787,1720444885033402462),(1788,8117490733720443977873),(1792,12544276920213017632850),(1793,107599010100150317097787465),(1795,12027664488512367419431),(1796,277331515718200808123054522372),(1797,56494461720635688431518377297777827901),(1798,98967322140813),(1799,13208337187768711651407),(1800,12986944721041146249247),(1801,140202431144134),(1802,42374132388109497791104689175079125030),(1803,23690420328),(1804,544992736026804256),(1805,1076486768202145926),(1806,981886983952621719),(1808,16712081609),(1810,1153045214564835529),(1811,38388006967749042185756752),(1812,1139534415615606988),(1813,110510717608068),(1814,13490364549),(1815,139103321890964),(1816,206716307038281),(1817,1540353673946349638),(1818,140754468339879),(1820,1080956277666685031),(1821,64080447947945132453707920),(1822,6678284371163511169097),(1823,140203907670193),(1824,1035941177416278153),(1825,609136020865038158979241525385),(1826,136904566972512),(1827,9113718510239037694120),(1828,140204444524769),(1829,1013431426824708302),(1830,1540300897656692758),(1831,4464580493531580858400),(1833,4686035996356855111709),(1834,1148557009711120574),(1835,206716307120201),(1836,4464621025928227135520),(1837,9933299845),(1838,10537279621),(1839,7010550965365929853073),(1840,16980582646),(1841,136905708314825),(1842,9187514494832574906515),(1843,10671423623),(1844,10671497351),(1845,13208377720165357969481),(1846,14093884491596093440062),(1847,140754602655916),(1848,92918800089223),(1849,14429520007),(1850,14429593735),(1851,1035937876733272169),(1852,1212551),(1853,1613957),(1854,140203907219615),(1855,30225949719762040749342724),(1857,73752887527039391577047172),(1859,959370086871089300),(1860,73753367372096930460377261),(1861,1035953272043544681),(1862,4888635188481643205678709427503273),(1863,1080990367828877417),(1865,633901773675297423283573186764),(1866,1108003720128938134),(1868,77380661420846272550281435),(1869,1148557009576845532),(1870,140748159950993),(1872,93089354384378223936118804),(1875,1098995419684708530),(1876,17249017982),(1877,104466222629009),(1878,49187399129987718734578821521469390853),(1880,77380144848956865694474416),(1881,8191286718314182787217),(1882,1531279404348022804),(1883,13134590746619634556964),(1884,1153054010859307209),(1885,1153024870847832212),(1886,136904298971356),(1887,1098999269653364869),(1888,1153061708514320543),(1889,11342684293),(1890,9002898420463094104198),(1891,12987016787982039638033),(1892,1031427680908943508),(1893,9445881521099398504670),(1894,140202162692255),(1895,1040449725517054102),(1896,70126147096801536703266948),(1897,1040457422299799716),(1898,77380144848956864352297136),(1899,110512261218452),(1900,1153060607929000143),(1901,604186376475677435718452682900),(1902,1031441426750709908),(1905,42540427911506070350592978073182109865),(1906,1153045214564835473),(1907,1108003719927685270),(1908,1121518367436087446),(1909,1098995421161300116),(1910,1148544913002610895),(1911,1121499673456427156),(1912,1013427027905642644),(1913,1108007568553951367),(1914,1121518367436087431),(1915,77380661380308926490812592),(1916,1108003719927357575),(1917,1044931881915957383),(1918,1139528917520589001),(1919,139102651064477),(1920,103365905580191),(1921,193528073035870),(1922,8560329692229227577479),(1923,1153060607928934588),(1924,139103322226908),(1925,1031448024156020871),(1926,1031445275242733716),(1927,1031445275242733749),(1928,118209647952019),(1929,1098999269652856979),(1930,1153049059701104804),(1931,77380144857966262831538351),(1932,125908377215123),(1933,140754200354985),(1934,140750106206353),(1935,9445872513900143747260),(1936,1153060607123661005),(1937,936859236700815493),(1938,1135039063399170237),(1939,1108007568822427783),(1940,127008023060627),(1942,9150634525732254580777),(1943,7933032307332180639879),(1944,1585320400987086877),(1945,120958427046042),(1946,544992735221399620),(1947,1108007568822427798),(1948,1153058410315186405),(1949,13490110599),(1950,228706539601976),(1951,4464503925739234983958),(1952,9335137994716412084412),(1953,132504641413286),(1954,1153058410315161769),(1955,1139534415078768836),(1957,117110136520868),(1958,13221675141),(1959,9371954918370355814558),(1960,105015844151468),(1961,8560302672830822645896),(1962,4464575992129231691817),(1963,604186074244249544311061151885),(1964,71637415128354257066598598),(1965,140754200338601),(1968,1819487788119474205),(1969,125359158239381),(1970,9408911461862038323398),(1971,11363464597822077575188),(1972,1121531562649362633),(1973,4686036005155297280032),(1974,1139543212715376797),(1975,1842018980395655174),(1976,111225640025578960065265737),(1977,123709689569481),(1979,1031444175731146949),(1980,792726454291046533),(1981,87421107634311),(1982,135803981824147),(1983,1711436586065240093),(1984,1711437685778194461),(1985,1711436586065240109),(1986,12986944728737794744337),(1987,12986944728737324982289),(1989,15385147538217070116909),(1990,1032501536198000833635782402089),(1991,1585336894332600351),(1993,42374213577183543791396743290506854422),(1994,1098999270056042692),(1995,1098994319703179412),(1996,139102919499972),(1998,99135939067026007887781958),(1999,140754200223925),(2000,1153061705090981983),(2002,631423777755100336306609701014),(2003,14093884498193632993367),(2004,140204444549301),(2005,117111478722729),(2006,125906632220841),(2009,1693419987928547369),(2012,69291202203611430998818861072796524585),(2013,140752589652175),(2014,11342610565),(2015,995412079304810661),(2016,13208413752811003355174),(2017,1031445275242807497),(2018,1121499673456427141),(2019,132506252427473),(2020,140753663148218),(2021,36573732668496475066900521),(2022,633901773527669423098173825172),(2025,1153060606586691772),(2026,92918531563652),(2027,108202919607636519910301769),(2029,1085491219550249117),(2031,544992736026689568),(2032,954862087519248519),(2035,12618036865013211799574),(2039,15385147574503101579341),(2041,12147892357),(2042,14429888659),(2044,4464580493530171179025),(2047,36574175444404036694171677),(2049,1080989268317249641),(2050,4464580493531580456989),(2051,711654512695975969),(2054,139103053717710),(2055,9933308036),(2056,87421308944516),(2057,87421107634308),(2058,128104447385748),(2059,1080973868241920017),(2060,13577312602188096593959),(2062,61147003104704681136616215439278194764),(2064,1040455223679312073),(2067,123708548235321),(2068,38386900045993434027507756),(2069,123709689569425),(2071,1693419987928686648),(2072,13909331477518141268036),(2074,16712130662),(2075,136905574121574),(2076,126459139006569),(2077,9371954918371362455710),(2079,108202698242201285311119367),(2080,1121506819946389668),(2081,8892402627796626940069),(2085,111225344864159682557190192),(2086,11342626951),(2087,140749300940957),(2090,93091014604860055328464916),(2093,71939646596761015184359593),(2095,8707908163811694452869),(2096,12618144951404268740681),(2097,1148550411634647206),(2102,116561924391109),(2103,120960574890117),(2105,963883583378350217),(2107,14295728309),(2109,1204360),(2110,4464580493530640916497),(2111,136904567349449),(2112,140754200338633),(2114,13208765042928458195045),(2115,14905532195049400811564),(2116,14295302277),(2117,99135754595085519656919108),(2121,1148557009174192318),(2122,15100870713),(2123,86321730224262),(2124,1139534415213011077),(2125,1035945575865442455),(2127,118208171507848),(2128,31131795439656287464644612),(2129,179771359150084),(2131,122060220711071),(2132,135802303979684),(2133,609136020496080757307890385044),(2135,1711437685778645052),(2137,886468435344661454830715985993),(2139,1585336894333050960),(2140,12987079847173117632585),(2141,14295474326),(2143,37783433354955437638303817),(2146,10067517575),(2147,93091014622876103306788905),(2148,1035941177416278159),(2150,11363757331797856657444),(2151,14093884496543895789647),(2152,732891937652797084356793671688),(2153,1711436585125765173),(2155,14093884498193834369118),(2156,38388007003775639510040632),(2157,13577312605488242360365),(2158,1010270297401734464000242696237),(2159,1711436586065731661),(2160,1697925787183620173),(2161,15385147574503235821645),(2162,990909025943101573),(2163,8117454704923425013893),(2164,13208422760010325221414),(2166,99135754491495030974652433),(2167,117111478624413),(2170,13208337187768711503919),(2171,117108055801989),(2172,1585329197751713865),(2174,14647097629632178044934),(2176,13577312602189103489072),(2181,563016479982190648),(2192,7010605008561659625614),(2194,139103321890992),(2198,13577312604388730724423),(2204,1148550411634647238),(2205,732893450322704615037775151112),(2208,207263781003284),(2209,16980090908),(2213,1720444882952626235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3463dc85bd01a1 0x3d1a26bc0cd1345 0xf4c5038365093a 0x166c2ca84570a5a) (w 0x290a278c39d0a1e 0x41c768452b9db2 0x16d62558bdc8ae7 0x135c329c7bb0f49)) (q (w 0x29c2352c0d10d33 0x135c35287bb1db2 0x16f426b40d181a2 0x152c44146998d32) (w 0x3d04426803a8d4b 0xee32f862b0a1e 0xea364c6310631 0x1eec278403b8f72))) (q (q (w 0x24045c9899d1456 0x1a64364872d11ee 0x26ca278c4d701a2 0xde42fc803b0632) (w 0x34434c84f10bd2 0x194a01dc9a7019a 0x3b6c3bc40d18b7a 0x3a9c16c87010e0e)) (q (w 0x14aa1bcc3250e2a 0xec06684d10f46 0x4241bc403b8d32 0xe2c2e340cd8a1e) (w 0x135c066803a86f3 0x7041bc403b8d32 0x27ec0be83a8819b 0x1d6c53a89bb13ea)))) (q (q (q (w 0x26aa0bec7b50f72 0xde601d817d0e82 0x268c25e877d0161 0xde4320863f0f62) (w 0xec4d540b181a2 0x5f405885bb01a3 0x2c4c48340b18076 0xde6038901082fb)) (q (w 0x12f609c8e7917f1 0x2c60588abd01a1 0x346300836b1bbd 0x43da268c4f50a41) (w 0x2cf439744d780ee 0x14ae3488cdc89e3 0x32320c6f109c1 0x2d4c25d46539be2))) (q (q (w 0x1a661878b888d23 0x100c24086a92085 0x15cc26346c98452 0x183c82545738992) (w 0x1d5620886588e73 0x383c21786e309a9 0x192430186b68ed3 0xfbe37683ee8ed7)) (q (w 0x177c2ee805703c1 0x1e1613888748eeb 0xf023cec5031e11 0xca43bb47a19de6) (w 0x13456346678cce 0xeb427047a593ae 0x2f3c33587768f63 0xdac6c147778812))))) (q (q (q (q (w 0x1ec62ac87b08f6f 0x1f561ca867719a9 0x5b40b580250139 0x5ae19c87f4804b) (w 0x16ba3f2c5591c49 0x20c09c47eb8e26 0x1e1465d47f78226 0x138438185e68ff7)) (q (w 0x32c44d5481d8e52 0xb245db481f893a 0x2a3c25d84c10dce 0x1ccc48188f90fc6) (w 0x328c60189ab0606 0x207c27086eb0dea 0x138240fc64312f2 0x1c4c2e28ca30e06))) (q (q (w 0xac40f899e9077 0x73440f484d81c2 0x213409c8021133e 0x110422287fb103a) (w 0x102441785590b32 0x38ec092811f0fee 0x42543dd8a9120da 0x145e28185170a26)) (q (w 0x10223fbc1250019 0x15645e747fb8882 0x21363858acc903f 0x2e4c5eb87eb1349) (w 0x240447f85b9104a 0x1ccc0e6890311f2 0x1214308832b1352 0x26744bb892d1e0e)))) (q (q (q (w 0x213484a84091356 0x154c2cd84571f76 0x262c4cf87bb0b2a 0x102424385178a2e) (w 0x16542a98fbb0b36 0x2f3a2dcc4b30f76 0x207c2cc47eb88f6 0x12cc3f58516903f)) (q (w 0x1eec2dc881f0b72 0x156477285168b73 0x145e3dd850f179e 0x267c2de8f210929) (w 0x16547dd855310a6 0x1eec2dc85170b36 0x2a41dd80588a2f 0x34092805300ce))) (q (q (w 0x140c08282ab0eee 0xd7450e8e2f04d6 0xc947fa885d10d6 0x145c38b912519fa) (w 0x3de404f40a98f76 0x77c71a8cf9090e 0x2cec09c832919b2 0xa8c03d836306c2)) (q (w 0x4f420441df8f76 0x3b8c7f0812d0782 0x8a414285bd0fe2 0x9e459d8785045a) (w 0x2a43dd828f06c2 0x1254714859a825b 0x1eec05481df025a 0x4f63758a5e825b)))))) (q (q (q (q (q (w 0x267c5dd887907ad 0x1864135c9ab133a 0x1e1437e85df0bd2 0x1eec147836104f2) (w 0x17a413543bb88ae 0x1dc437787130bbe 0x139c72183950776 0x41ec258805b027a)) (q (w 0x3c8420c8113023e 0x4b4289859b08ae 0x2cec3c28285109a 0x1eec147836104f2) (w 0x2ccc099412d8152 0x3de47de412d825a 0x1eec1478785025a 0x154c3ce412d8152))) (q (q (w 0x1eec66c8f06827b 0x4b609e812d0812 0x9ae2f4883b2005 0x1dcc26087131775) (w 0x23ac47c8647151e 0x267449689a90e5a 0x1902135c26b133e 0x9ac4d542858dd6)) (q (w 0x143c83681df109a 0x2a41b1827f1f76 0x1664220882f0806 0xbec3dd812d0ab2) (w 0x3ef40158ab701c2 0x3364006836306ba 0x138c08f81250152 0x15643dd85990882)))) (q (q (q (w 0x1e1410a41df825a 0x1d47de802b051e 0x49408f800d03be 0x15642cc844109c6) (w 0x2a63dd80a9025a 0x2a464c87e50811 0x347a054c7bb027a 0x13dc2bc412d8dea)) (q (w 0x16d209ec4e309ce 0x17d484541df8a12 0x1a6c1dc8f6484d7 0x332c0f585b085f7) (w 0x1f7448d891d1446 0x19242cf90d70cf2 0x1dc808892683d7 0xde449743bb80fa))) (q (q (w 0x4cc73c83bb12c2 0xca453143798272 0x8ac11682aa8777 0x44e402b906287af) (w 0xb1e18682c689ef 0x140e4598b030e61 0x143e37d870709c1 0x16ba289cb5f1341)) (q (w 0x237432e451788d6 0x119468e45b59062 0x16f629b83a88b73 0x1d8c320c74711d9) (w 0x1d24320465d9aae 0x1dde638835c8c83 0x1e162528541140d 0x3ce23cec56b1a61))))) (q (q (q (q (w 0x197c60f47dd8c4e 0x1d1453387808fd7 0x192435981528fe3 0x16b62d687668d67) (w 0x207e3a8879f1e3d 0x2b222c9c5150b25 0x114c7d2483b8866 0x214e0c98727089a)) (q (w 0x12ea42ec0e721f9 0x11340c6486f8946 0x1cca43ac4e30172 0x5ec7ef48798bf6) (w 0x143464b417b8b06 0x7ae2f881ea9103 0x160a441cc4d0975 0xaa41b0453d8a7a))) (q (q (w 0x1ebc2ad8598910f 0x119c06881fe9127 0xd9c3278a1683ff 0x175470385d2912b) (w 0x2a3c5168bcc8ba7 0x2a12452c73111f2 0x144426448ad8f82 0x238620b859491a7)) (q (w 0x19e43a2884f0d6d 0x1652427c6490bd6 0x241e2a988f38a02 0x1a9a487c123161d) (w 0x24a62f185dd04ea 0x24ae1ae8aeb06c5 0x32fa4a1ccd706b9 0x40a24adc46701a2)))) (q (q (q (w 0x176451a90e104be 0x25e6297858292bb 0x1584059497b88ce 0x26062ac8ef28ac3) (w 0x3d924c1c5531de5 0x1bf43ab8759110a 0x1eac765868f0c3e 0x262636f84d8910b)) (q (w 0x9aa4c8c60f13f5 0x9ae24f84b716e2 0x10640e1802107e5 0xfce5b185bf049a) (w 0x2656880867f1bed 0x56e36f86dd02b5 0x2df24cdc1070999 0x23e451689d78c92))) (q (q (w 0x285e0ad875e9417 0x3250dc1091d0d 0x2f241664a1d80ce 0x300486347e18fc2) (w 0xbb2513caed145a 0x12da176caed145a 0x28ee5478a231516 0x1632521c7211ed1)) (q (w 0xee42954a4b88c2 0x299e1c08ed094bf 0x29c606584470185 0x3b723eec7bf0fb9) (w 0x159c79b4a6794ce 0x2e5c2d386869507 0x1a1e37081ec8b4f 0x2d1a556c4a90489))))))) (q (q (q (q (q (q (w 0x113c2704ab38c72 0x102255ec7290bba 0x2b1e28d850914e2 0x2b2e39483b918cd) (w 0x1022567c50d1761 0x241e4178acf120e 0x1cba0a7c4f5029d 0xac7de48239046)) (q (w 0x2bee0cd8ff895eb 0x3cda580cdb717a1 0x1a1c1664b0f8aa6 0x233c46487e31226) (w 0x85a343c6491d6e 0x3be46754b13854a 0xe0c4cd4b398436 0x142628484ca9337))) (q (q (w 0x2d92469c10311a5 0xe1463d83f908fe 0x8d411982ce968f 0x132c0118c78969f) (w 0x14444698e790272 0x16de2db89ac96a7 0x16325afc7ab1b01 0x2d966d685038a06)) (q (w 0x3b525b5cdd1162d 0x101c2934b718cd2 0x14dc6e64b898806 0x2e9622184969733) (w 0x2c2a5d8c3871de1 0x2c7a585c59508f2 0x28d2427c84f154e 0xc0c19a876114a6)))) (q (q (q (w 0x213c13f836306c2 0x25a427c7450c92 0x2ea04bc4050a2a 0xbd41a7427b84f6) (w 0x2a9e62d87928a2b 0x378258fc70f1f29 0x1ad452d88e90dba 0x9e411748e98c92)) (q (w 0x374c3a58c4a976f 0x218e4348863106a 0x1b6c36c8251176d 0xa5c354425185ea) (w 0x8cc75b46a98da2 0x360a119c64d15ae 0x127c6fa464d8bd6 0x28be5178582976f))) (q (q (w 0x1b6a0adc15b217d 0x1bbc39e46a98d52 0x174a5e6c7210e7e 0x218e5888a5110c6) (w 0x2e5c045829718e1 0x183c14486bc979f 0x2f763718dbe8513 0x13525f6c6210e81)) (q (w 0x21aa5f9cdf7195a 0x297a435c29719b2 0x19843b24a5f8e52 0xf02600cf7717f3) (w 0x9ea60cce131e4e 0x1c641c7427b88a6 0x8c6118858c88a7 0xefa60fc4a909c1))))) (q (q (q (q (w 0x10221dfd13909ee 0x1eb47654c339596 0x636052818c986f 0x11142208a371451) (w 0x220e5968882946f 0x7da435c7b910d5 0x99c28f41f7802e 0x2ac063451f8e4e)) (q (w 0x1c9c1b84c5b852a 0x7dc25d43718f46 0x1e8c28f41f7896e 0x185c13a85e28a3f) (w 0x1a9c39483b30b46 0x1b41f842758d42 0x319e8068ebe8d43 0x35b263cc4031e9d))) (q (q (w 0x31ee34a856b0e4e 0x297a64bc367096d 0xe41d54a5f8c26 0x160a1d5c3d307ba) (w 0x15da64cc53b08b2 0x1c9c6de4c9d8d4e 0x32b61a48d349953 0x1242658c3bd1d9d)) (q (w 0x337a248c2a90f86 0x41c8724cbb820e 0x33562998ac8997f 0x4c266bc2a90195) (w 0x1ca42724cdd8206 0x33ae29f8ffe99bf 0x35677a80d51dd1 0x13fa676c7c3159d)))) (q (q (q (w 0x2f1a06bc4c701ae 0x2f1e14a8d1518e2 0x1992678c7ad1b1d 0x116470846658f3e) (w 0x33de13b80ba8f3f 0x366a34cc7450d31 0x25a67eca23145a 0xe3204bc00901fe)) (q (w 0x251a68ec0290842 0x4da4c6c98d0202 0x10b43b44d1f8246 0xbd41218f50885b) (w 0x139c1f38e408487 0x129c2a743e79dce 0xd0489044a7894a 0x184439a43419a2a))) (q (q (w 0x153e7ab842889cf 0xb9a3b4c6050e59 0x28ac26d84d50dc6 0x1c6c74442e79622) (w 0x34c659e8b7c9a47 0x2f2269acd1d0b8d 0x26ea447c88f01da 0x264660589851322)) (q (w 0x2f261b590310e69 0xfe22cbc4a10b2d 0x302e1bd84818902 0x1faa40ac2e91029) (w 0x1fae32f87651f7e 0x1c6c0e08bc105b9 0x103c7ce4bc185b2 0x2e4c47c8a2d16fa)))))) (q (q (q (q (q (w 0x37da69ec72d1202 0x35165088d4384ca 0x1e920a1c1430321 0x38e43f341918e16) (w 0x1c2e385882c8f4b 0x21323f3c7ad1d81 0x1c8c60b482d8f6a 0x13ee11584fa909b)) (q (w 0xf2444c7131111 0x1c6c066403d8f86 0x14ae309852a819b 0x28da4c1c4af1305) (w 0x1ee42094a378ad6 0x35862ff872c8827 0x2af2429c57110a5 0x90c1284abd8772))) (q (q (w 0x946187888e8487 0x28ea1b7c7b906dd 0x17d4438488f86d6 0x28ee1148e8c90e3) (w 0x42aa2b9c7190ae5 0x1e45a34d679dce 0x2260ca8088968f 0x10d2358c6b10d65)) (q (w 0x7a428b44358c1e 0x16be30785ae8a2f 0x32c062826d0175 0x1ace04083f6818b) (w 0x30e484a803d1825 0x6cc032803e9ad3 0x26742fc89a680cb 0x1941178a3b1adb)))) (q (q (q (w 0x90c17a8479090a 0x1f0c152836106c6 0x4646b490950bd2 0x8b42398c9c80cb) (w 0x1543ff86b3141a 0x44c006826100a6 0x409c5a3868b20f6 0x19401e80811136)) (q (w 0x12cc26990951ad2 0x19600185e9009a 0x3402a8b0707e9 0x38403280030bd2) (w 0xe546438b7e8227 0x3fc5f586c3188a 0x4e408a8113168e 0x12cc040813720f6))) (q (q (w 0xc2f4849f009a 0xa089c00318da 0x1bc006422d98da 0x226c345907b0b52) (w 0x44c716822d0102 0x2c4a037c0030966 0x348c0db8fad1786 0xf403741138b46)) (q (w 0x90e3e18eb8845b 0x1bac6f486470ec9 0xc2f48bf308a2 0x127c59585a30b96) (w 0x127c2a081f684c3 0x11445f8826088a3 0x28b45158a511656 0x23e447b90e3151e))))) (q (q (q (q (w 0x19424f87310e8a 0x26b42d2806f078a 0xdf45fc4261809a 0x11ce02689ac88a3) (w 0x442c6f48e0b1b71 0x28b4547849f07fa 0x26ba1fec73111f2 0xc2f48409075e)) (q (w 0x1dd2359c2610b46 0x9a636a85df04d2 0x1bac134868f135d 0x17a4359866108a2) (w 0x168c037848b0006 0x3a62359c261045a 0x26bc361c7ab0eae 0x98603782610d66))) (q (q (w 0x17ec01ec03d12ed 0x1ace0378003134e 0x2e1c6fb426184c2 0x14a620185288eeb) (w 0x37a41fe85ab1b71 0x23e45168a8f0006 0x38045be43fd8e62 0x438c0fb8a2d151e)) (q (w 0xc1fe87451656 0x1bc35583c5093e 0x294451588f9151e 0x7de032873111ee) (w 0xff64f78607130d 0x108c1ca8e330b21 0x1eac5c786d11eb2 0xff40fb8a890d1e)))) (q (q (q (w 0x1cc447b8a2b045a 0x17a424f804d0966 0x1bc24580650006 0x2d7a037c6b304c2) (w 0x3f1c5c541f79c7e 0x1eac2f4868f0d86 0x8c0f38218845b 0x1b6c242838d000e)) (q (w 0xa74331803f0366 0x8a41168e771d16 0xa011c7ab0bd2 0x866037803f9ada) (w 0x157c10c83bf1871 0x866001806f09a6 0x1e5c4bf8d4f1721 0x1eac34788851d96))) (q (q (w 0x12cc01182191ada 0x1bc08c806f0006 0x21f437440238006 0x8b608c80028433) (w 0x1c6c1e381b71051 0x18444bb42618b46 0x18444ce429d933a 0xff661c8002878f)) (q (w 0x3e0c32c448580de 0x1d147b788dd16fa 0x262c15e8c468b23 0x384097807504c2) (w 0xc2f484bb0966 0x3cfc08a8a8f00de 0x2cac26a85410432 0x23dc8718a511456)))))))) (q (q (q (q (q (q (q (w 0x1d14032873111f2 0x127c24285a50b96 0x26bc001806f053a 0x1bc4ce8023073e) (w 0x16ae8a08730873f 0x262a011c023135d 0x16ac2c8829d0226 0x28b42d286ab0bd2)) (q (w 0x23e43a290e30006 0x12141cf80230e62 0x26b4032806f045a 0x1bc0018d6d009a) (w 0x1963a281ec8047 0x1be39187110879 0x44e31a87bf1741 0x2ee20f6c1051f79))) (q (q (w 0x31f413286ad0862 0x8b66538df70b06 0x171214ec19b125d 0x2a621cfc617070a) (w 0x121639485a30c2e 0x3c7a2c8c10505b1 0x1c4c3dc865f0ffa 0x1c9c2ad8ef28b57)) (q (w 0x1ace07d8f128d5b 0x7040db83df04d1 0x22742d187290bba 0x9a638d86130eca) (w 0x37da1efc43311c9 0x393a217c431085e 0x10c623681990a72 0x10ce12f82650bb1)))) (q (q (q (w 0x23ca2b4c5691a5d 0x1e8414246d18aae 0xf661ca83d88db7 0x166c2af85551c95) (w 0x1ffe579898a8f43 0x34e426f84492135 0x1f42cc859b026e 0x12365f69081091a)) (q (w 0x166c27985290af9 0x1b8c25f45298b32 0x15f62c98de2897f 0x5160a2850509fd) (w 0x141625585011f85 0x6dc7d68ab7042d 0x20a60708c0c8b27 0xfca43ec7ad1b01))) (q (q (w 0x1c642d18ed30702 0x12ac2808a6c87e7 0x32ec0108f96910b 0x3762084c71d0212) (w 0x79c10a48e58dda 0x128425187f291e7 0x3cea3f9c4c10976 0x3fd4006497f824a)) (q (w 0x23ea51dce2d12fe 0x161a47dc11f0962 0x6a46814a6d92ca 0x6a630486e31c06) (w 0x4e2544cc1506ed 0x14dc6a24a998206 0x11b40cc858c95e7 0x160c40b86ba960f))))) (q (q (q (q (w 0x23fc5eb8901116e 0x298483d8c08902f 0x73c2ea4b13826e 0xe5c6ce4b478cfa) (w 0xe261c484c8872f 0x1b6a5afc6ed0f21 0x2e8c3b346db8de2 0x285c63087b6970f)) (q (w 0x14b41ca82848f6f 0x425a5c5c1ff12b6 0x2e8627183b500fa 0x148620184070a41) (w 0x237420086591bd1 0x227638c889c91bb 0x10025d1c0ff1b15 0x9742ec442d885a))) (q (q (w 0x103c3af4beb84b2 0x20c446e440f8b06 0x4c00c882291bb 0xa2632882888033) (w 0x23b21f9c61707e5 0x119c7ef4bf18a62 0x48c1a4885297e7 0x105620a84c890a7)) (q (w 0x4322594c4071651 0x110c0594bf9889a 0x324061841b0926 0x3bba249c0a500ce) (w 0x27a604c2b501ea 0xa5467c80c90836 0x1efc65c409f8452 0x21ac63b8dd68837)))) (q (q (q (w 0x311615283250e2e 0x22a631588a9043d 0x2a4c1fa84190ff5 0x157c3c34c6d8c62) (w 0x31de647898a8f0f 0x262a643c5551501 0x18740fb4bd397a6 0x3eb44c541f78916)) (q (w 0x260c4c08408991f 0x1c943ab87949303 0x57c72f8c70993b 0x32e615b8ca482bf) (w 0x10e456487f51b61 0x50a691ca110f02 0x50e68a829f14c6 0x2d0242ac8551895))) (q (q (w 0x33362548ccd2132 0x2da2697c1251961 0x2a3c1878b7f0dbe 0x26a25b4c58d1162) (w 0x399a69cc99d1c42 0x30ec6854d4f80da 0x30ee73083250f6a 0x342e1928c4506c5)) (q (w 0x2b4a6b4c5651651 0x15bc52a4d7986ca 0x36063778dec9af7 0x5125dbc537176d) (w 0x14442ca41458aae 0x360e2088e088aaf 0x3ca41d986a10019 0x23bc71581308d43)))))) (q (q (q (q (q (w 0x2ae62868ab89b0b 0x4ca6c5c97f0019 0x229e16c81b5114e 0x363e38e8ec51845) (w 0x365e07a811f1dad 0x357453d8d0905b1 0x20434542d9864a 0x13c62788b7c9a13)) (q (w 0x166a5b8c2a116e1 0x220a6cdc59909e6 0x5cc2cb4d9d861e 0x452c2c3840f045a) (w 0x29443a2853f194e 0x8fc48088b711ee 0x1cb447c8a2d16fa 0x36ae8698ac8845b))) (q (q (w 0x32ba6c9c7191b25 0x32be14b8dd718e2 0x36b619b83391591 0x313a0ddc1bb0b21) (w 0x326d7cca71a66 0x215c19d401f803e 0x155464e48578fb2 0x1924300815a9b7f)) (q (w 0x2e2c5cd892882b7 0x29447d389a1157a 0x267c33b89d71216 0x1c3c4d789a30e7e) (w 0x1ea43e086ef0de2 0x1c2c78d9037135a 0x269431187210b96 0x1382311c9a914de)))) (q (q (q (w 0x1c2e1ca852d093a 0x2fb239fc1a71a01 0x360464049298f82 0x1ea47d389ae957b) (w 0x19dc0d38aaf1236 0x1c443a08bcd1316 0x56c4ce86211902 0x1344d6849f0c06)) (q (w 0x2672310ca6f134a 0x26b424f892902b6 0x268c53789a5009a 0x26a431189770c42) (w 0x1f8c57c90548c43 0x180c0aa88a3119e 0x317c4c541558c92 0x42544bb81550c07))) (q (q (w 0x5564d28a91135a 0x243437880971865 0x47c3e08c5d001a 0x317c0e681331cf2) (w 0x26a4578815501c2 0x18844d08abd1776 0x56a04bca6f0c46 0x5560ff895b0e16)) (q (w 0x5540e6c82d1359 0x2af44ce80971346 0x188c39086211342 0x25e53789a51352) (w 0x49408f8ce50019 0x25c4cf84a90e1e 0x12a45a08dc68c43 0x3d340838aac8e17))))) (q (q (q (q (w 0x1c3c5378cb10e16 0x267c31084a91486 0x14dc60e4621812e 0x119c3878b19135e) (w 0x268405889ad0c92 0x188c53789a50c42 0x290c4ce89a91346 0x257a310c097133e)) (q (w 0x14dc29c89af14aa 0x314c31046238a5a 0x25e3908097133e 0xc0c1928dcf1359) (w 0x18860cd8698864b 0x19245118a2d16d9 0x1c2e0a781668d33 0x232442384bf1701))) (q (q (w 0xc3c07688c7059e 0x29cc04b44bf834e 0xf7402f81a88e23 0xdac30488771192) (w 0x25c3df87108353 0xf2602083c8812f 0x2872268c4d102cd 0xe22388c1311746)) (q (w 0x4ca1c4c40915ce 0x1c246d54721a022 0x231e47085989147 0xdfa467ce750019) (w 0x363c4c548e18fee 0x238408f837e921b 0x2a1c447887291c3 0x34022818a90e7)))) (q (q (q (w 0x28e468f8ff505ee 0x48c6a942f78246 0x28e45a081329253 0x3fd4655900e92b7) (w 0x287659a81010646 0x285c21c81a91225 0xdac0ff815b11d2 0x6a6233860f0c92)) (q (w 0x1a620ffc4ab0a11 0x28b43248cfd0b5a 0x16b6664888c8a13 0x1c82307ceef1315) (w 0x37c234cce691fe6 0x1c1c74147219ee6 0x2f740ad488d9b8e 0x2d6a0adc64913ae))) (q (q (w 0x56a474c69b0ad6 0x25c40adc36b0c02 0x405c49b4a1792da 0x14bc3a38a309487) (w 0x28c63df8bce8e8f 0x258c4b48a1712c1 0x20ce4198860942f 0x204e18688130ec1)) (q (w 0x1bb414283ff0db5 0x19236dc55b07ff 0x2672032d0d714a6 0x1f044274861915a) (w 0x29be2808b1e94ab 0xdf43b68e211e49 0x6dc65185c12152 0x1bdc542870d0c72))))))) (q (q (q (q (q (q (w 0x438c582476d9cc6 0xe8c07780e7151e 0x2d5c6a6891b074a 0x23f4311849f1f4e) (w 0x169431c90371342 0x1bd483f8d390e1a 0x267c4d187451cc6 0x21847ad87b5135a)) (q (w 0x1dd23b6c76d1316 0x2b223baca2b14a2 0x119443148fd8942 0x17ac60a8a5b1216) (w 0x1d142cf86790c92 0x228a431c745219e 0x16e435b912d1aee 0x332c5eb8de91a8e))) (q (q (w 0x246c48e891f145a 0x2704037898b10c6 0x271c2f588611386 0x16e63248745012e) (w 0x2ce457a8b131bd5 0x25a43788c11129e 0x1bc68f873d1316 0x27bc04086390e46)) (q (w 0x1be04b8a850f6a 0x27446a680e11135 0x2a143da89ef00de 0x67c75b89a680df) (w 0x328404b80811672 0x1d14324875f1222 0x18e4391873d0de2 0x228c43189d29147)))) (q (q (q (w 0x1d7c4858a51012e 0x228e3a28d390c92 0x3e9c85b86af03a5 0x245452888b71146) (w 0x1d14324875f1216 0x1bc4d68a851a72 0x2a143da8d390eda 0xfe41b2864c80df)) (q (w 0x239c48d84571446 0x19243a285eb21ae 0x67c13f90408c9b 0x288c5eb8eb70d6e) (w 0x1ade2f5891b123e 0x86c13f81cb17c5 0x228e04086392082 0x9fc58880bf0439))) (q (q (w 0x67c75b88a1118a 0x17ac32480811146 0x277c52e89dd0cf2 0x193205fc639012e) (w 0x273404085b90a6e 0x1bc4e38cc3138a 0x388454287b5017e 0x218404b876d1a72)) (q (w 0x127c25b406f8c72 0x1cec386863e817f 0x299a2dcc0970e82 0x287c60b8bdf000e) (w 0x18b404b82450df2 0x31a2122cf190702 0xfb42dc464d8e46 0x2186123905e8edb))))) (q (q (q (q (w 0x2ca2450c5530811 0x35c26548c58e4e 0x35e3a985070e2a 0x1022191c3231315) (w 0x1d4e3688ced1372 0xf0a473cf77098d 0x1014749491f956a 0x26e65bb90d6880b)) (q (w 0x2706324864f02a5 0xd243d4894315b5 0x6f419082da9287 0x296e24e8b249387) (w 0x3252ec7a91881 0x48c038807d1cca 0x299e04b8e691a3e 0x262a1bccb4306f1))) (q (q (w 0x41dc4c545bb8b76 0x218c52989d694e7 0x1016283840490c7 0x2d6a283c6df14fd) (w 0x1c9c2b58a290896 0x117429a858293af 0x28a6091813288bb 0x1f22529c103167d)) (q (w 0x1f261a4856f024e 0x16622b8c5711d65 0x2c344c947a18f42 0x1e8656787a108f2) (w 0x24a2116c22d189d 0x165c5644993875a 0x8fc19c8173085e 0x311c2c38583081e)))) (q (q (q (w 0x28b43a28b7d1422 0x352c48088b711f2 0x14fc39888f714a2 0x165e5b9840882e7) (w 0x29fe1b08bfb06b9 0x3cba2cbcaef0b2d 0x40843904a87875a 0x311c6d984f09523)) (q (w 0x14ec29887451a7a 0xdbe3f5836e955f 0x1e4a2b9c3810ae5 0x262a3c9c6971e2e) (w 0x378c6a941018202 0x306255aca830812 0x262a55ec4070aca 0x1b9c40942b5856a))) (q (q (w 0x1ff637687fc9027 0x1aea57ac7191801 0x199a57cc6811ab6 0x8ec56b46678f72) (w 0x2ef423183dc8477 0x86406984d888c7 0xf443e78433094e 0x10d4870876b079a)) (q (w 0x1a046ad87f515f2 0x28ac47c87450c22 0x23dc21f8a511622 0x23fc5eb89011726) (w 0x34e030805f1cae 0x34c10cc8ed16f9 0x23dc21f88f9145a 0x216419d40d39cae)))))) (q (q (q (q (q (w 0xa244158227022e 0x13545088d45079a 0x28ac06984a50a82 0x23fc5eb88f714a2) (w 0x28da069c0611cae 0x3682113c8930f5e 0x6c44c5433b824a 0xf363bd898a8363)) (q (w 0x262a16dc2db1315 0xb744c542df85be 0xc5e18b898a85bb 0x262a190c3211315) (w 0x3d44c542e185c2 0x416082898a81eb 0x262a21ac7171315 0x1c6c4c544a58e3a))) (q (q (w 0x6d60da898a894f 0x262a199c2b90665 0xacc4c542d185a2 0x6de0db898a8567) (w 0x262a0dec1bd1315 0xae40e141c18382 0x72615c81c88387 0x262a0e2c2b90389)) (q (w 0xcbc4c542d585aa 0x136659a898a865f 0x262a340cb2f1315 0x1fa44c54717982e) (w 0x1c76655898a8e37 0x262a3b5c8b91315 0x322c4c5477b99a2 0x22e661a898a8fd3)))) (q (q (q (w 0x336a56bccd31315 0xb8c4c54b058572 0x2c36683898a85c7 0x262a589cc831315) (w 0x24144c547998f32 0x230e461898a920b 0x262a58fcd5f1315 0x4444c54b2f98ea)) (q (w 0x29ee53d898a8223 0x262a59acc6b1315 0x38b44c545e58bca 0x2cfe787898a9673) (w 0x262a5b6cec91315 0x3b144c54b779f8a 0x2e2e75d898a9703 0x262a5cdcf111315))) (q (q (w 0x293c4c54ba39f3e 0x2f367a5898a949f 0x3b425eecf331315 0x2b744c54bdf8572) (w 0x15ee2bd898a95bb 0x262a5f1cff51315 0x38f44c54bed9fe6 0x3f607e898a97f7)) (q (w 0x3f82600cfa91315 0x3eac4c54c158572 0x1fe63fc898a982f 0x262a60cccff1315) (w 0x5fc4c540a18142 0x1a2e345898a82ff 0x262a051c0a31315 0x16844c54c1d9c5e))))) (q (q (q (q (w 0x42e085898a8b43 0x262a42dc85b1315 0x186c4c5410f821e 0xb6016898a8c37) (w 0x262a158c2b11315 0xc744c540f981f2 0x30d615c8d90863b 0x262a50dca1b1315)) (q (w 0x3344c54c419c8e 0x2136426898a819b 0x262a629c2b91c19 0xae447a41138226) (w 0x986130898a91eb 0x262a2a7c2b90a9d 0x22144c54bc19782 0x9a6134898a910b))) (q (q (w 0x262a0f6c1ed1315 0x23944c545938b26 0xfce15c83f291cb 0x262a2c8c5911315) (w 0x229c4c541098212 0x28ee51d898a914f 0x262a62fcd0b1315 0x6ec4c5441b8836)) (q (w 0x3116622898a8377 0x262a604cc091315 0x34244c54c699b2e 0xc96192898a98d7) (w 0x262a16cc2d91315 0xbdc4c54c3b9876 0x287650e898a85ef 0x262a58dcb1b1315)))) (q (q (q (w 0x37744c546998d32 0x2236446898a98eb 0x15ca4c5c9c31315 0x1f042cc42b98572) (w 0x61e0c38cf68ae7 0x270e306828b1045 0xe7a640cc151cf1 0x15146d6439f8b46)) (q (w 0x29444ca4c838a9a 0x265647f8bd711ee 0x23e40778c93059d 0x170a645c9030fc6) (w 0xf6c37781cb0faa 0xd940cf86470d76 0x23ac23585170406 0xa2c0318c431386))) (q (q (w 0x182c1e286ab0e56 0x24045c98903104a 0x7a481788ff17ae 0xbae07f82ea88d7) (w 0x37da3eac1a1059d 0x13d40a548eb9936 0x3dcc81088c49387 0x23162ad85991d72)) (q (w 0x239e254871911cd 0x1a82621cc5b17a5 0x429a350c3b31e46 0x32f43cd4c5b8ade) (w 0xebc34d8625103a 0x138438186ff09c6 0x34fa1d7c3b30e52 0x41c602469b8952))))))))) (q (q (q (q (q (q (q (q (w 0xed46968e94903b 0x2ae48378b40980b 0x12a455586eb180a 0x2c2223fc47f06f6) (w 0x41bc07b800d024a 0x22ac2644aab88fe 0x2aac26586eb1302 0x13fa455c47f0952)) (q (w 0x10242a98f3701b2 0x1bac37687b11156 0x12a423f8aab0996 0x102408f84e888ff) (w 0x1ec623f850d0a02 0x13141f885e1003d 0x13341c187f6803f 0x13a42ac8285003e))) (q (q (w 0x12a42048f731bc6 0x1ec423f850d0a02 0x341da8dea803f 0x15943c84285836a) (w 0x1fc223fc7270eae 0xec28944c58be6 0x1bac37d82de89d3 0x1e460cb8f8e85bf)) (q (w 0x5ba3d8c609111d 0x1c2e11583270e16 0x1a465768a8f0d21 0x2a02455c1a12275) (w 0x26062ad8893082e 0xbf427581231c39 0x2a06092813085fb 0x1ee453f4aab80da)))) (q (q (q (w 0x2bb6013809c9573 0x3eca14ac29506b1 0x2fc2584c8b31606 0xeec0454bf195f2) (w 0x1f32045c7b914fe 0x3b0c6e343bb85be 0x19243db4a7f8206 0x67c3f047b78bea)) (q (w 0x1efc31a8740980b 0x324e3db88628c6b 0xb7264dca8f1d69 0x20a197c32f0202) (w 0xeec46180210c5a 0x1d0462c81391cf2 0x2a9a461c7cd0df6 0x19ca650c8e505be))) (q (q (w 0xad416e4ca38ede 0x32f60818edc9957 0x332609a8349141d 0x6fc2e382530061) (w 0x3326664879a84a7 0x26ac668c03b1341 0x43347c1895c99a7 0x26b426e86790e8a)) (q (w 0x240c3f189a1134e 0x2c4451588f9145a 0x127439788f714a2 0x26bc4d58c0d0952) (w 0x94c33985c7033e 0x334c67487190e06 0xe542f489771352 0x1be437f84a91992))))) (q (q (q (q (w 0x11241d88b43001a 0x185c20183f10896 0xdd41fc862d0c52 0x112e1c08f19143e) (w 0x7040668ca305c1 0x3478682530896 0x1c6420183b11686 0x18a41f887030e0e)) (q (w 0xe0478c8a1f07f2 0x1541b48134819b 0x185c25480cd0786 0x287c1c083f107f2) (w 0x130c09a42e19e32 0x185c25483c300aa 0x287c1c083f107f2 0x1d821e1cf19019a))) (q (q (w 0x112e16489ad0dc2 0x1d864a2830f1359 0x240c3f180e10896 0x2d7439788f9145a) (w 0x13bc323866b1356 0xb841e18f0d0a9e 0x17a431680cd0812 0xe0438c837507f2)) (q (w 0x3c6450f84ab0e06 0xb8631689aa819b 0xf0e1c0810717be 0x301a225c4170a4d) (w 0x33a40cb85391536 0x149e1878a5712de 0x3dcc22583c31e19 0x19ca1e1c4ab019a)))) (q (q (q (w 0x2a4c0d98dc50832 0x1c0c1c0871908aa 0x26aa20cc0cd0956 0x12a41e18103048a) (w 0x1e6c4ed43c38832 0x20f4531852f0a62 0x40643ae88ed141e 0x59c0fe86bd0276)) (q (w 0xc0c4bb828b1b0a 0x433449682ed1352 0x23fc41287e317ae 0x2d74397890311f2) (w 0x4ee629819f0bd2 0x42842e7875d0dd1 0x7f418686bd0d76 0x23fc41282ed17ae))) (q (q (w 0xa2c7d9890311f2 0x25f44ef89e11266 0x3c2f48b5d0276 0x1e6c502400f833e) (w 0x2c244b890b714c6 0x261c49d89e50862 0x171c00789d913fa 0x1bfc37c82530ce6)) (q (w 0x2d7422b8a1f093a 0x10ac7b9844b0986 0x17a42218477088a 0x1c641c0870316c6) (w 0x102423a844107e6 0x33478c84ab082e 0x130c80783c30952 0x1b945a3400f9e32)))))) (q (q (q (q (q (w 0x2c4475082c91182 0xc3c48188f70fc6 0x277c4f0894d1f66 0x22fa09dcb5d12fa) (w 0x6840d286e5168e 0x1722129c2cf0592 0x25e447643f38506 0x249420586448833)) (q (w 0x1af43a3828b1592 0x252c50483f30832 0x94c1878307061a 0x240c3f18457093a) (w 0x22dc47b8b111456 0x1cbc47f8bd71202 0x115618787da8863 0x25444a0843112a5))) (q (q (w 0x4ec39788f908aa 0x484656443196ba 0x14b4502893b12e2 0x160c85b819b032e) (w 0x1cc448088b70462 0x10c44ec895713ca 0x17a431486170066 0xae4277800d01c2)) (q (w 0x2d74007906f1e1a 0x3dcc22b84a90702 0xf0c78c84ab019a 0xe0438c8c6c801f) (w 0x3c6450f84ab0e06 0x22243fd42b9819a 0x1aea1e1c70307ea 0xa2c33c85371bca)))) (q (q (q (w 0x24e44aa819b0863 0x26144f189fb13ea 0x29d45ad44c39342 0x18b4669454f9406) (w 0x12a41c0800f0786 0x3c6425580cd143e 0x130c2a7400f8572 0x112a1e1c75b0a3a)) (q (w 0x115c1e1851d82fe 0x268401d851c8787 0xfd42f486170786 0x111423b84410886) (w 0x105c122840908ea 0xae40078b3f06d2 0x12a450f80cd1ee6 0xe0437c87070956))) (q (q (w 0x33445c4400f9e32 0x2762066c417092e 0x1af2122c94b08aa 0x11b414583f30832) (w 0x25044a9892508ba 0x1f6c22a830712a2 0x255c236907c8573 0x23e415c89fd1276)) (q (w 0x23fc5eb8901116e 0x279215ccb5d0e5e 0x91415c813b8276 0x3341f883b1201a) (w 0x2d7439788f90066 0x14347b981a2819b 0x1b47e183810a0a 0x3c4cd8f19001a))))) (q (q (q (q (w 0x11dc69d41a38e32 0xfc402881628573 0x254c1f98d8882c7 0xc1c18689511282) (w 0x6321e1c7db08aa 0x14e41e189710242 0x3f7c2c184f309ea 0x4ec0b184570896)) (q (w 0x2f5c15c900d048a 0x23e448088ff116e 0x384066872f017a 0x2f65ae806d0066) (w 0x112a066c6171e09 0x138c1f8900d09e6 0x1b409283b5150e 0x4ec3d280bc8277))) (q (q (w 0x1545a28496817b 0xfd45c4841702c7 0x636318831906ea 0x33476e876b017a) (w 0x3c6400681a300da 0x32f47e187191336 0x63205ec381001e 0x3c6400681a300da)) (q (w 0x32f47e187191336 0x58a0c6c381001e 0x3c6400681a30882 0x3f0c20b87191336) (w 0x149c5a24163801e 0x115c80684971402 0x26144aa89e3082e 0x78e69481e2848b)))) (q (q (q (w 0xfcc04483031ab9 0x22d4323880317ae 0x14e42c48de71176 0x162044c19b0516) (w 0x2244b78a5703c6 0x111c49c84c31406 0x10ac23b84431712 0x27d44aa8985048a)) (q (w 0x17a431689e313f6 0x1dac22b816307ea 0x1b40668edd01c2 0x68c09d80bd1342) (w 0x1c644cd8f19001a 0xe040078cbd1f86 0xb841fc4059831a 0x3403680bd00b2))) (q (q (w 0x1c644cd83811e32 0x38ac1fc4059801e 0x26ac71080588113 0xfd402b8f42817b) (w 0xe0403680590c52 0x4ee48f900680af 0x268c09d8b5d0a05 0x13cc27a83b500ae)) (q (w 0x1b420480cd07ea 0x3f0c20b8457197a 0x22423a848f0916 0x3c6438c899b0c52) (w 0x3c3b580bd00b2 0x3c4cd800d0702 0x2a92007c7191e32 0x1cc202bc7ad0686))))))) (q (q (q (q (q (q (w 0x1a415c40599a62 0x14dc33c8f6a80d3 0x2c4461884d48113 0x14d433d83a31456) (w 0x28ac29b8aa2817b 0x350c68c40cd94a2 0x236c6d887d11ba2 0x4ee32c8c9911b2)) (q (w 0x4ea0b1c53f1a95 0x16420782e9047e 0x4ee3a28a11188e 0x3dc20c6c1231569) (w 0x19c54041a388ce 0x19344c183c083c7 0x11841e942458e46 0x421c3f742b986ce))) (q (q (w 0x128c0ab80110fa6 0x11847f78a4b07ba 0x8fc3f98db106ce 0x311c55780590742) (w 0x2a3c2fc85310a76 0x240445b8b9311f2 0x1002008c7451c62 0x174a02cc5450a9a)) (q (w 0x1e043ec86dd10d2 0x96487442e19b4e 0x10a46f143199ab6 0x101c122437587ca) (w 0x1d146234245812e 0xf0e01987f28703 0x149468e841d09a1 0xe407790a287cb)))) (q (q (q (w 0x130468283ab0946 0x119c1b38c970572 0xae642e87f28073 0x1dca1d5c54306b5) (w 0xa02203cf1f1b3e 0x2bc1174419836a 0x102200ec403003a 0x2cdc09940af8cd6)) (q (w 0x14e4592441d8fd2 0x1bac2354477893e 0x123e0f4872b0b5e 0x2f44238885f02a5) (w 0x1a0c2a3843688e3 0x10de5288a2b085e 0x3352255c53f194d 0x40fa261c5870f3e))) (q (q (w 0xabc0d282531092 0xb2416786e5055a 0x2f0c2c942538bfa 0x2c5a157c619191e) (w 0x306c2f144d1a1a6 0x2df44d744d58bbe 0x66c5b444f3935a 0xf961f2816e89eb)) (q (w 0x140e236819b0b19 0x267c282c0231341 0x141c6fa451d9346 0x149e34888f88a0f) (w 0x3459983b51d29 0x3c6208b2f0222 0x371a2a2c4a9182e 0x12a41b484a519c2))))) (q (q (q (q (w 0x2e6a2a2c9a10a8a 0x3419183171386 0x1dec56e84a51702 0x39e22a3c3691452) (w 0xe2c2a2454d86d2 0x26843bd854d0a8e 0x10d42f282d88a8b 0x16263d48ba28a9f)) (q (w 0x313a2c9c21f12ed 0x2cd43ca45af8c22 0x26ba2e4c55b0f5e 0x25dc30189ab0b5e) (w 0xb7c2e4871d0606 0x26b44ce802111ca 0x3ef460e8b390272 0xb7e4d081051346))) (q (q (w 0xb8a2d7cbe30019 0x18cc16e42e38f72 0xb7c2d745c9886a 0x327459442df9342) (w 0x35722e7c7271952 0x10d43198a7b0846 0x1bbc38282dc8ba7 0x25dc30888828c5b)) (q (w 0x26ac070899d133e 0x26aa322c6030606 0x33bc65b464d8c06 0x43644d74659917a) (w 0x1f0c1ae83350cb2 0x42544bb804b00a6 0x1784296855b0c8a 0x39e4092813700d6)))) (q (q (q (w 0x1934054897f135a 0xa2c4ca87f280a7 0x26744d4892d135e 0x1cbc4cf88f9151e) (w 0x425432680531322 0x19c035855b12ee 0x39e409b85e101c2 0x180c054897f135a)) (q (w 0xb7c01981251346 0x2562029c9a10a8a 0xb7e4df893d15f6 0xe5408f84b11a19) (w 0x119c5e2800d0b06 0xa022a2c8b71726 0x32301c1010646 0x129c16e46459e52))) (q (q (w 0x2fec62789a50606 0x31dc07a82b5135e 0xf1c2a3800d133e 0x2512326c99d12ee) (w 0x1c4301892d15f6 0x151466746598042 0xc0c62789af0e4e 0x26a40d489a51782)) (q (w 0x34326899f01ea 0x16c4ce86590a8e 0x26920d4c977078e 0x34322a2c99d17f6) (w 0x5fc2c186c50e0e 0x24044a288b70202 0x19362348e3115f6 0x19dc14587df0e71)))))) (q (q (q (q (q (w 0x168c67785e71352 0xc8c4a245e78e52 0x179c4d3864d15f6 0x26744cf892d0a8a) (w 0x153403380490096 0x25dc1e381a9024a 0x1b403b85ae8093 0x12602989a10092)) (q (w 0x32c40d4c5fb134d 0x14b46fa849d1c32 0x2b0400683b509c6 0x4d4070810501ea) (w 0x6ee19081ba8a8b 0x4942d7cb390019 0x257c0cb8545023e 0x347c26c8977128a))) (q (q (w 0x136602480531342 0x22cc58183c70e59 0x25140cb8d948a8b 0x89414188268bcf) (w 0x65c21d84390eaa 0x160c46c8859162e 0x143e9875f1fbe 0x128c64c84590f8e)) (q (w 0x3ad43f9836d0dbe 0x28b45eb84c10976 0x23e447f8b03151e 0x1cb444183110612) (w 0x4040708033128a 0xf1c527899d00a6 0xd540c940058a8a 0x267a112c0a50926)))) (q (q (q (w 0x13644bb8369000a 0x27ac0cb8bf2800b 0x290a21dc94f12d2 0x119c4d444a397ce) (w 0x8b44af44d9933a 0x8b44df4545935e 0x1409c464d92c2 0xdac58640058092)) (q (w 0x1e444b4404991f2 0x269232cc9f1129e 0x18cc396899d0092 0x160a024c005135a) (w 0x22dc02584eb0a5a 0x1cb40928901025e 0x704251804b801a 0x216c15882e30e0e))) (q (q (w 0x10d408080f9065e 0xad40e0804a81f3 0x172414086c50e0e 0x24f2025c4a30c66) (w 0x3f7c3f9819b1932 0x240454788b7128a 0x128c4ce872d11f2 0x41407a800d0066)) (q (w 0x26b402480f901c2 0x12c02989a1000a 0x14c00289ad0092 0x1ee462f40499342) (w 0x144d680490097 0x25843c889468093 0x254c3c8896c81f3 0x3632158c0f908ce))))) (q (q (q (q (w 0x257a158c2b11082 0xad42e442e38a7e 0x7042c8470381ea 0x1c0c31988cf0383) (w 0x1244d08005135a 0xd3c053809e8e8f 0x27e00380670926 0x9c053ccf9045d)) (q (w 0x3438e81bb0b22 0xc7468a8359013e 0x18cc029857f0e8e 0x26b4024804b0e06) (w 0x29c1ac431d800a 0x345438e81bb004e 0x216c0f182b3001a 0x12418e8101065e))) (q (q (w 0x1c0c31984351342 0x267a024c005135a 0x153448640a7821e 0x18cc4cf810f86d2) (w 0x78e4d08005135a 0x22f40fd836f196d 0x78c51d80490bd2 0x18cc087843512ee)) (q (w 0x1264d08005135a 0x185456a83711805 0x1e8c53d87510ba6 0x43c02487270bca) (w 0x144d684350c66 0x16029857f1342 0xc0409780d90fed 0x2adc10682b30eb2)))) (q (q (q (w 0x10640d8834306b2 0x12608083230c06 0x47c0928fbd0019 0x1a7434f83c081b3) (w 0x43e393879b09d6 0x14b42b790071c31 0x52c429840883c7 0x10a40f1810f09fa)) (q (w 0x2f4c1a9809b0cde 0x15fc24c8321062e 0x400c0068b9b0962 0xd0c1ac409b9476) (w 0x26c14081b1041a 0x1ec00689050722 0x364097806b00ea 0x28c11e80490a4a))) (q (q (w 0x1262bf83451476 0x3404dc1252099 0x126024810501ea 0x1cb42f4802d2005) (w 0x128c2c688b31606 0x3a3c1579002805b 0x128c01683211fbe 0x2bfc3458284805b)) (q (w 0x36663480810c6e 0x144d08c770091 0x2e7c4df404980a6 0x43e62689f1139e) (w 0x17a43158c4f165a 0x6d420c8aff0606 0x43a0a5c345020a 0xc4463e410f989e)))))))) (q (q (q (q (q (q (q (w 0x12841b385d51aae 0x32cc4a789f113d2 0x2a3c5fd84bb0982 0x23dc58888f9145a) (w 0x2dac6d741b58e5a 0xc447e086550d0a 0x27144e38b7d1aae 0x2c440da89cf1292)) (q (w 0x1cb447c8a2d11ee 0xcc4218d02836b 0x13043a28d73219e 0x26d44db800d0976) (w 0x3d40da8abf137e 0x43c181828101c2 0x23e447b8a8f14a2 0x187c31581cb0e5a))) (q (q (w 0x52c1528aff042a 0xd1402489a101b2 0x26fa0dac053000a 0x2fec32c40f981f2) (w 0xc0c78080f9133e 0x240454788b7021e 0x6dc0f1c72d11f2 0x36415281b50362)) (q (w 0x1402489a1068a 0x6dc61c41b580a6 0xa940da85e9043e 0x141a289a101b2) (w 0x404599812e836b 0x364024814b036a 0x52e4d08005068a 0x52e0a5804b1359)))) (q (q (q (w 0xbe40f18b671d15 0x18b41ac81b10422 0x36415286c50502 0x3d44828b9b068a) (w 0x30a41928c24836b 0xa940da832103c6 0x3d4482834501b2 0x19d4213816e843f)) (q (w 0x3f7c22b86d519c6 0x8bc5b382791d16 0x1bbc1ac81b10422 0xc8c30181470dd6) (w 0x2e6c482821f079a 0xa9400680f5056a 0x1d4035834501b2 0x1244d080050296))) (q (q (w 0x42a10fc9ad00a6 0x30e40f1410b8202 0xa9448281b50642 0x42c4d6834501b2) (w 0x12410f800d01ea 0x1d403589a100a6 0x168210fc0050296 0x251a11ec94f0336)) (q (w 0x8f45fd8279853a 0x6d419081e3187e 0x42c00680f5120a 0x1ac1a280d9054a) (w 0x26c2085c07b00ea 0x12ac4b141b58c9a 0xcd47458545139e 0xd640d8821116ce))))) (q (q (q (q (w 0x180c0a386c50c5a 0x3d45cd89050646 0x87c085800d200e 0xd1406c82a5135a) (w 0x52c03d807500d6 0x268402980050092 0x494738404b8096 0x1c0c3198419001a)) (q (w 0x8540ee863a81b3 0x1ac78081b10d02 0x401c1a2802c8217 0x2fdc08d41478202) (w 0x10ec2c68583111e 0x240445b80f90562 0xb6c396819f11f2 0x27c64782b32006))) (q (q (w 0x51c151835906c6 0xd1431984350eb6 0x41400681010afe 0xa8c249409f8e06) (w 0x2b5c69a825481f3 0x3c0408581b10cda 0x412a085c633086a 0x51e4e789c91986)) (q (w 0x13043f98c9917c9 0x1442bb8279028e 0x14b405981930d4e 0x2a3c45b8bd70b06) (w 0x83c47c890111fe 0xb6c016872d040e 0xa3c64782b32006 0x42c13f8355156e)))) (q (q (q (w 0x27c34680f90946 0x4040068033024a 0x28ec06c80e1020a 0xd1421a86330e06) (w 0x25a2016c72b0afe 0x51c5fd89f1045a 0x81c107805c80a3 0x401c08086030c5a)) (q (w 0xa3c15187291fbe 0x1f1455b83170d1a 0x176395857f005a 0x6d402e87df00a1) (w 0x323c251868d2006 0x9fc55b82a3062e 0xb44d6872b0f8a 0xd8a028c57f068a))) (q (q (w 0x23e4547810f0606 0x1761a290030e5a 0x6d44b9811b0985 0x1d2432786510ffe) (w 0x1d8c3b389ff05be 0x240451688b7189e 0x15fc3e2872d11f2 0xabc12b8e8f0e56)) (q (w 0xd8c181832117a6 0x14402e81b70c06 0x1cac2bf87c5068a 0x12c51d802d135a) (w 0x14c4d080050092 0x25c43189b6800b 0xb64dd89bf136a 0x19240aa8e27138d)))))) (q (q (q (q (q (w 0x28e47ea404988ce 0x48c68f8be30097 0x26e429f8a1700a3 0xd143ad804913d2) (w 0x17a4391809708ce 0x5544f84049909a 0x1c8c5d180491696 0x56c4f64049868a)) (q (w 0xb402489cb1406 0x14c0028a3b068a 0x1444b6402d9342 0x31d44a988b10f22) (w 0x21341b58a1d0bd2 0x34e44e489eb13fe 0x144d0802d13f6 0x28fa016c053068a))) (q (q (w 0xb44d580498e46 0x26aa016c9a1000a 0x1401689ad105a 0x1c8c089402d9342) (w 0x6dc45440519356 0x144016405d8af6 0x26aa016c0051342 0x8943ff4051800a)) (q (w 0xd741598aea813f 0x180c0bf80b386c6 0x3e607a8caa81b3 0x21ca085c54d0a8d) (w 0x233a087c60906d6 0x267a089cbe317da 0x37208dd0071bea 0xbdc0c58f0107ae)))) (q (q (q (w 0x14b44c5811b14c6 0x1784383849d095e 0x4dc070804507ce 0x18fc00681251cf2) (w 0x42c50e8a3b17c6 0x4d438383e681bb 0x213439180970c1e 0x213439180dc8217)) (q (w 0x2e8c3df809718b2 0x2e941f840dd8226 0xdd208dc4df18f2 0x52408d850f09fe) (w 0xacc31f866f1196 0x1c7408587010e0e 0x21345bb81c10b22 0x6ec0048113012e))) (q (q (w 0x1dec29281051452 0x1efc50e882d1cf6 0xf0428740099746 0x171c339840318f2) (w 0x1fa431f870505a2 0x39ec51480091476 0x37400381050376 0x2e8c4268c590f7e)) (q (w 0xb40288097105a 0x26029857f1342 0x26aa016ce1b0f35 0x144d080090b12) (w 0x25bc04f8938800b 0x163429681970336 0x27ec233857f21f2 0x15442c3400992aa))))) (q (q (q (q (w 0x45450940519496 0x27e0908a5880a7 0x4ca06ec537194d 0x4e2085d00f023a) (w 0xb72085c10b0e3a 0x2722089c6ed0e02 0xa08dc9c50142 0x26a208dc11b1826)) (q (w 0x6c402b41478142 0xc30389a912ee 0x15c63b89c880af 0x46a02bc9a5000a) (w 0xa0400280570d56 0x129c2e489ad1436 0x183c4d5405785ba 0x59c0a78c188293))) (q (q (w 0x26ac3d4892a8297 0x52614081490566 0x51e0de81471349 0x31dc1a28b6d0235) (w 0x3b1a0a7c149000a 0x3c4978961116e 0x1cb44d28e591202 0xc4cf80a1200e)) (q (w 0x8bc14a89a30c1a 0x1fe463b81470686 0x52402b82b3000a 0x26a40a789770502) (w 0x51c1a1879b0a5a 0x52414081130d8a 0x3454576414f98ee 0x28f41ac8167142a)))) (q (q (q (w 0x56e495878d0aea 0x1e6c1a1824b0e15 0x1b1400284d302b6 0xacc14087f90226) (w 0x56e0a48057056a 0x6c616c82671ca9 0x6c44d681470685 0x52402b86f318ee)) (q (w 0x53a0dac6c50502 0x31dc0d889ad02b6 0x1b140a480570de6 0x28b45c2875e829f) (w 0x1cb47c988f90dbe 0x48400681c115c6 0x140a68a79022a 0x1bcc0d889ad056a))) (q (q (w 0x25dc08986c517de 0x229c12082ab04da 0xacc1408eab18ee 0x53c1ac814900ae) (w 0x60c097414d836a 0x71c465871d02ce 0x60e0e0900e82b7 0xd64120814d02b6)) (q (w 0x6d43cd814f114e 0xad414081130d8a 0x24b20a6c14900ae 0x53e4d1895f160e) (w 0xacc117826f06b1 0x15e0a6814900ae 0xa0402b824106b1 0x153c0a389ac80af))))))) (q (q (q (q (q (w 0x31dc02b8343037a 0x15e14086c50292 0x51e002803b133d 0x51c3628e611355) (w 0x51e4d6800508e6 0x26ac0a4c097134d 0xd2a0a6c0050b7a 0x10f44bb871703d6)) (q (w 0x65c044415b98b2 0x5240ad8961128e 0x26ac00285370d8a 0x26a44d789a3029a) (w 0x2692044c14700ae 0x51c4d480890142 0x129c05982dc8143 0x22439587c50142))) (q (q (w 0x15c14081470eb6 0x109478e809c8113 0x2f740b380271196 0x3644958b8b0456) (w 0x106480740278502 0x232c0a5409d9812 0xacc04e81830502 0x15c3e2860f1812)) (q (w 0x29a013c089004e 0x140448027009a 0x15fc269851c804f 0x1404ec9ab0113) (w 0x71c2a183588143 0x1e6416e84a71856 0x39e409c81330042 0x15c140800509a6)))) (q (q (q (w 0x183c50d80a0814f 0x34035813881b3 0x29c20c80d9056a 0x16ba013c10b004e) (w 0xff44cf409f813e 0x3407c84a71356 0x840028a731cf2 0x1efc05940a78502)) (q (w 0x29c09c40b38c1e 0x29e01382810166 0x4ca059c7450661 0x1e0c48e8b5500a6) (w 0xd144cf8d170e8a 0x142698965054a 0x15c013810b1346 0x20ac07587ce80a7))) (q (q (w 0x99417488150082 0x2e3453e80cf047e 0x2edc5198f6b1732 0x23ba075c49f0166) (w 0x401c0bf8c2b141e 0x134c6eb82a90566 0x1043f740f9800a 0x2fd4067801702ae)) (q (w 0x292405f87631426 0x24745478a2d16aa 0xd6419a87831236 0x1d1400280eb01f2) (w 0x5c539899e802f 0x268c4b2828100a6 0x15c01380a70216 0x15c4d7800509a6))))) (q (q (q (w 0x101c0888512802f 0xacc1a78bab1e86 0x31142e4835b0e0e 0x5c4d684350f72) (w 0x1426980a70216 0x9c02b82810226 0x24ac15980d8802f 0xa0401380170f86)) (q (w 0x3459780a0802f 0x9e44d8e791672 0x1f401387c11185 0x40d2013c89b0272) (w 0x115c4d789a910e2 0x71c3ff86270a52 0xeec461805b0042 0x16ec09c81150f9a))) (w 0x31644ce8b190f82 0x142698c910266 0x5c31983210646 0x21804e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,704564),(4,479158783560824216994248115384675872612404),(7,15369674953),(8,1416267481397000359887586179749392075603771438),(10,15099961385),(11,12617678900),(12,36573843276889027957301253),(13,126033025614159698469126149),(14,62871780409773532097249425),(15,123709488275657),(16,1121520013548879924),(17,123703179010133),(18,66498447197157976588894352),(19,123708548218932),(22,5172633493308243056726681073467526),(26,113945095813304383760269319),(28,3791573152993061268954940170891597545902514229),(29,139102516093015),(30,132506252288040),(31,1035937873578877013),(36,136904567349417),(37,92918800072841),(38,16979255381),(39,113260906135695),(40,7139720170695059831999186044452894),(44,1837538473331490847),(46,1085493416090214452),(50,38388006967746293205286972),(52,932355636938809479),(55,9187433422340620279880),(57,923348437818286213),(67,5760397469055007308873330329813009),(68,123709286195287),(69,16980517023),(75,2040039),(77,14429790343),(78,136354543075415),(79,905310946209185844),(81,140754602500148),(84,16980386007),(87,1139541013222342862),(88,9335079439123485098071),(89,4686035998008270110752),(91,140204712976573),(92,67102983763327300746215558),(94,124825760307802113252712527),(95,186922815889476),(96,61151911480016112704235382378603331625),(98,62871743390167550533894278),(99,62871669742819887648219278),(102,15237582622516415488022),(104,15385147569556373020745),(105,2576175541247758888266520236204041),(106,9187478466036428349572),(107,9335052420825128517766),(110,38388007003775639711572030),(114,140754602557597),(120,92919404068999),(121,999920074226901139),(122,10000425012),(126,959376683135295540),(128,10537312308),(130,10000310324),(132,117107183362100),(135,30528955996465789567008785),(139,119998505593084561550729220),(140,131954818097257),(141,594280135450786654539836219444),(148,999917328266420359),(150,138003139313814),(157,4259959620605676836575332649299982352187465784),(158,628947897159989211547749826710),(159,2576175538829796645141711352627231),(161,8191151593282797183118),(162,9224385467181551575197),(164,2039910),(167,1585390224741105777),(169,6653432566578965862614287772098630),(170,609131483703406362285637804105),(172,4132331908230315040784),(174,544992185599828041),(175,57430950017113410491261069),(177,1720444883153936415),(178,1085494518890438791),(181,14093884496544566468639),(185,38388007003771790615314463),(189,106389936706580898015338527),(190,63477857651019558896096098023565983775),(192,76472675419213486240227473),(195,927846536733384838),(198,1108003719524982943),(200,139104664338552),(209,111225640025578960065405001),(212,126451958226985),(214,85767611654165),(215,17249067120),(219,125905424130100),(225,774711505958502453),(226,1026915284316102709),(228,1026915284114505781),(230,16711868540),(232,1139527817203277981),(233,1157518019946799189),(234,2140029502325107515398),(235,14093884489946221633567),(236,792729753027379335),(239,1148538315798208669),(245,38388006967746293205286953),(246,11342487604),(247,1040442027324833961),(248,9408947495606255083677),(250,178676679950412),(251,1148550411634614473),(252,99139185842619912226086985),(253,1080973869852729385),(255,1098998719897116820),(268,940872817863856748068170317870),(272,140754602500253),(275,140202833797327),(278,38388007003775639711555615),(280,4464580493530641137696),(281,911231467998003576728762228781),(283,37480832969660160073408558),(284,4575076290594685100060),(285,911162256773433676025727131685),(289,132506252460233),(290,1121520016971981000),(296,562996686424023069),(297,487335527000788921866500850143328215572500),(301,124826276857169123925016614),(304,574474002144062851230515363892),(307,140204712960191),(308,596759038729724023150615363636),(309,34155954825252360547803204),(313,609136323133382041685091147919),(314,76775645059170552631640265),(317,131402243891334),(323,13134568225872583925796),(324,111225787599515054718165033),(326,4132331908230449299472),(343,1040457419548074036),(348,119998431765570922264043526),(351,544988887534469152),(355,93091900048575593386975273),(360,103915862663220),(361,314470925933248783541657018376),(362,134702859329588),(363,108202919607636519171989542),(368,4259929638372505559577604093013725535137021996),(369,86869942214751),(371,1022627332334852472087108960296),(373,7231862353554427674757),(374,15385147540416294723620),(376,1697919188435976265),(377,126035017979635242799374362),(381,9408884439714182652111),(382,4990076945549982334363380362035355),(383,314474552673922235021151223861),(393,9408839379524156366998),(394,140750106230943),(395,12685107252),(396,945894393560854487196821233711),(399,139100905914525),(400,12684992564),(401,12684861492),(406,9408965504507206557855),(409,9298010295745312423989),(413,1040449725718405255),(414,12818825246),(415,6247130727656345772873487743090694),(416,6530863560755663478926),(417,17114325164),(418,14295572532),(424,9445872513900345131069),(436,14295408692),(440,9408979025751919280343),(442,4787225613019065034864830428250252),(444,959340392741060624),(447,1040453574142902404),(448,572025880273453112),(452,8043739796118229385349),(459,99135754568063921825587208),(463,9003051565391755378821),(468,4685981958111276752969),(469,9445876983410548121758),(471,9408879931166014693577),(477,1153058404811571252),(479,77077913371533560258347208),(481,12544394002806669385748),(483,109959283810345),(484,3136266277243238670357),(490,17248821368),(492,12101960385858816737288),(495,1720444885033148487),(498,5111721881338268821715183434104972),(499,74357535124984168784773257),(500,117107787366534),(502,1148553161084838065),(503,9039760383413524357277),(505,111225344837137533896089641),(511,633902378212016725990781411528),(512,224306412503116),(514,77380587606847829990662357),(518,1585399016740077641),(519,114860939934234693262360653),(521,1139543212245459132),(522,990909030037299348),(525,136905372450868),(526,73752297217701735676936222),(534,8276109586725004828985677803298892),(535,1720444885033164879),(536,21103786602893413711380224452063395857),(537,13208337187766832455727),(539,124826276911211768623784006),(543,15237582624165011775561),(549,9298167940976811319452),(552,9003096602489420095689),(553,9039863975001919627396),(554,15385147538217069944852),(558,1585329197751656527),(561,7708127775836839348035373819830280),(565,609135714796201045502158250001),(568,3657474676341395199519452376469016105456287760),(569,8322211925),(571,3579060210201847390228),(574,9371981927318366920809),(575,1153061708313092311),(576,8892375591354986168456),(578,1040457422434017446),(580,8892253978219175354504),(582,1153058408905646225),(583,4103783616181339118666511976066854768490127377),(584,1085498367919530129),(585,594278926082371301625245606023),(589,136904834941028),(593,1080973871396167761),(594,16443416628),(595,16443547700),(604,99136086609449551411879953),(606,13221658770),(607,2535551290036761647530132134764573),(610,314474553374970580061743726648),(612,120960574849172),(616,122115527869582896510910508),(618,5172623585556725316543522345894022),(619,117111478468741),(620,131954817900625),(625,122060220711062),(627,1693419985244192809),(628,139102583201879),(631,120960574849181),(632,4686036011203349512248),(633,208924256993388),(634,37782510914157413711192081),(635,1148550411634647175),(637,95117487751301),(641,1585329197751181329),(642,123709420413013),(643,38387453493361539004235796),(644,15385147569556574478396),(649,16980295892),(650,1144019321397559454),(651,33618195383758859592642659868003948489212365709329),(654,117661972242528),(655,1148557008570081487),(656,1135030266232471759),(659,13909227870534435774484),(660,5192925808245413236151834838810780),(661,9076883578784258318534),(670,1585320400517718047),(673,139650795937950),(676,79172421296209),(683,1153045214564884637),(688,1013423726283423879),(689,1153061707440586911),(692,9408825870374541697174),(696,9408771827179013193873),(697,136904298971344),(699,1071984270166769830),(702,68010268689594547875405981),(713,1044931881580167208),(715,9335137987018555121821),(723,140748831056029),(724,1080990369707925609),(725,9335137994714465665188),(726,74357498236005668173193351),(729,761165517469425716),(730,37480722248663321169739820),(731,136904298897532),(732,9445854497302543663272),(733,1153058408100069428),(734,4685981958111478079561),(737,1062977070777794724),(743,77380661294733387281973420),(744,1711436583045472316),(749,9408965514403348095145),(752,122060220211335),(755,8228216216564708155425),(781,139104932864052),(784,38388006895683748143276049),(785,1126036802550620247),(793,16980090932),(794,16712081577),(800,4612240023311276949550),(802,1040449724912550020),(805,34156176249234388490338350),(809,8560226109437932355718),(813,74357830281905344559308966),(814,940872212958207061987766419485),(818,1148557009375371469),(819,139104395952301),(832,1044930232648269876),(835,309519165776233357734404456468),(840,15384967396431199903764),(844,87421107707956),(845,1148536116775346377),(848,1040449725382860996),(849,4706083592785844875715963922743428),(850,38387859348748909282582550),(852,633902075796053850299794325710),(854,1148541614467727495),(856,54504919637412299927791182603600052273),(857,1098999269652930707),(859,7768779433092911835847965144834149),(860,13208364209916567396390),(865,1148550411634614491),(868,628946386297930151885490462885),(869,12102005421855090458692),(872,1153045214363558047),(877,633902378212016725990982738120),(884,1878068121400131634),(900,14020088513050473570349),(904,707147614802559121),(909,140753663008820),(912,8560302679977648242821),(923,1148557009375527143),(924,111225344864155832655675433),(927,126035128867289459990110249),(928,17181909224),(935,140754468282527),(937,1153054010859233439),(944,138548934582325),(946,9003096605238333579460),(948,206716307021897),(950,633902378322701695680456827048),(954,1022576860456655824562393112658),(955,140750240465053),(962,12618144960200965808201),(963,1153061708514468047),(968,1585336894332592157),(969,633902378359595188228338614447),(971,1153061708313116862),(972,7896012694752540540980),(974,140202699579596),(976,1153061708514468053),(979,140204444647649),(984,15385039467770273931300),(985,86867928424477),(987,4612194981816908292169),(990,136905372737705),(996,1148536113151058067),(997,216055242866692),(999,218254266122244),(1002,93089501971846010809688084),(1003,15385071003414905397316),(1004,216057927548972),(1006,136905708413157),(1007,24764162152),(1008,4612068857384620294164),(1009,3547445),(1010,1153045214095073481),(1011,140203907473567),(1013,626471413245770012429454573768),(1014,837765749301084295),(1016,38388007003778938716012600),(1018,14093884496544566591535),(1022,1130533264211607716),(1023,140748159852596),(1024,3514653),(1026,139104932995241),(1028,3318049),(1029,3350817),(1030,1013432526336262303),(1031,9445746389467654250646),(1032,4686035998005988155421),(1033,940927521757234838585204973613),(1035,62645041934857467277418163357233053744),(1037,3252519),(1038,125908847075461),(1039,1148557009375502524),(1040,14093884498192089202719),(1041,36573843218337834285170696),(1042,3547433),(1044,9126993941),(1045,217707194990636),(1047,1153054010859249871),(1048,224854020571180),(1049,30226466282644251840389124),(1050,216060075294796),(1051,633901773564598946642567602352),(1052,222657145061452),(1053,28715308972093318854197292),(1054,15385134048311459332122),(1060,31131979875570177766735876),(1061,218259904036963),(1063,9445304991619027361893),(1064,4575067281746162974748),(1066,945894393560867997995703713862),(1067,283758665448914974),(1070,1787975784867209222),(1071,3252549),(1072,8560320682279919001733),(1074,3318085),(1077,139104396026033),(1078,3318097),(1079,186922681139219),(1082,67103315804720627518144646),(1083,3481929),(1084,1693419987257458729),(1085,136346421878869),(1086,9408924972660920287408),(1087,1153054010859249821),(1088,1153045213960839369),(1090,123709756710964),(1091,140753663148177),(1092,9335097462319832735945),(1094,604183655802197395708383887412),(1095,15385052987366054633508),(1097,140202833797328),(1098,114860497212371975625351241),(1099,34155954870293305093668937),(1102,8892393620049025999012),(1103,3514711),(1104,1013432526134952140),(1105,5050817694288225641233514119356517),(1106,4612231013361632346132),(1109,732893450322704619436090138632),(1110,136904298799273),(1115,3514721),(1116,140750240227380),(1118,1026930674324283433),(1120,6247130727656345772875137815838726),(1122,1153061707440644297),(1123,140752589668557),(1124,3481957),(1126,20771479613851007436457157337637167124),(1128,108313439240333),(1129,123709353918621),(1130,136904768676053),(1131,1153054010859167901),(1134,7707625168251068755515595341283372),(1136,127008492937348),(1139,8449599697538193727694),(1140,77380661434359820211380431),(1141,4686036011203483730014),(1142,37783101318059662709833774),(1143,110511455912069),(1144,1860053722890649650),(1145,69519728665474378209755270),(1146,70126110014145709307101237),(1149,140202833797267),(1150,25692736177649662017519660),(1154,1031417233333706804),(1155,1153054010859249877),(1156,32946549349750620708782124),(1159,123709488152735),(1163,572025878461530172),(1164,11342700679),(1172,118211393142943),(1185,1148555910400827551),(1197,14295416966),(1202,1144031963700273247),(1210,99136086609449551411879943),(1213,12987016787981838770249),(1215,14430052487),(1216,140202833797325),(1220,1540298698364862486),(1221,1099004215106576436),(1222,900801843922632732),(1223,107601666449312979251273769),(1224,1117024662406365289),(1225,118211393167519),(1227,1116974629257904180),(1228,990895282651799685),(1229,1098995421161267333),(1244,38388006967746292936851536),(1248,54504919637412299927881258994663759942),(1259,9445881522746920943823),(1283,12618036868861838114889),(1285,1697926886896574565),(1286,131956831363177),(1287,117658348609669),(1288,1720444885033271358),(1289,1540282755446382614),(1292,4612194980716322824228),(1295,13490077833),(1296,140202833838288),(1297,3416421),(1298,73753035317191153860919429),(1299,126035128835740070322806825),(1300,14429708436),(1301,3383639),(1302,3416445),(1303,4612235510914549940284),(1304,136905372197021),(1306,14093884498193834369086),(1307,1153061706769506511),(1308,1228933),(1311,136905708314793),(1312,1540282755446104086),(1314,140202833862860),(1315,9445881522748330311893),(1316,186922815889428),(1317,1585320400316342304),(1318,140202162667679),(1320,3383679),(1321,117111747322013),(1322,75263933877869715160621157),(1323,10671546500),(1325,7784962899952037134356),(1326,140204444188817),(1327,1085494519158989007),(1328,13490167941),(1329,12819202207),(1330,13208364209916567396422),(1331,136903627366545),(1332,4686036011203483385912),(1333,1148557009711145149),(1334,12987651859855224610848),(1335,1121520016971964612),(1336,932341889620869256),(1339,1148538315932745878),(1342,3579091736498884837398),(1343,73752887671172173986603165),(1345,1108005919286091926),(1346,140754200109225),(1347,968387732828618887),(1348,7708117872316525064977781128470532),(1349,107598235323379625314820132),(1350,140745542008872),(1351,3416405),(1352,70126220946838673094656133),(1354,3579091736498885148704),(1355,9127903364),(1356,14295474312),(1358,1040449725517078678),(1359,1071983720276877513),(1360,3449173),(1363,633902378359595187675495465104),(1364,29319919496390568237596692),(1365,118210990080135),(1366,1121514519011033236),(1367,172884214037719770796321564736345950699576),(1368,38388006967746293205008422),(1369,1121531561441304745),(1371,12483698857),(1372,16980517054),(1373,1085493418036633764),(1374,9408947489558740263112),(1376,9999908916),(1377,9445872508951536042172),(1378,117660965912709),(1379,66801010639403517983424648),(1380,3320765255823988736044),(1381,1040455223410835663),(1382,140754200461527),(1383,1153054010859233485),(1384,968384434159108228),(1385,13134545706772720951337),(1388,107598198429891477224464425),(1389,140754602557599),(1391,1153061704957296812),(1392,9187577558966287073376),(1394,107599010140683813456879657),(1395,121510330744989),(1396,1044947826982305928),(1399,139104395829405),(1400,127008694263967),(1401,14093884498192760496175),(1402,72846304058987637320040653),(1403,3579051200253008281620),(1404,945897415875457571913156132911),(1405,4464580493530171154449),(1406,3514709),(1407,1085495064887853192),(1408,14611532742961077518396),(1409,3449209),(1410,1135011021691519029),(1413,77380144799411771430019276),(1415,1108009218089869462),(1416,3383655),(1417,990909025003536436),(1418,77380587593335931865440432),(1419,222105241501740),(1420,17114800372),(1421,140754602303540),(1422,1144019321397502110),(1423,968343197439623220),(1424,8560320698775009263749),(1425,9002993009801110864020),(1426,3579091735399373602836),(1427,633902378470248625024578281678),(1429,115465033918169381509677135),(1432,118207634522244),(1433,14429642884),(1437,140754468339869),(1438,3121529),(1440,117107988676740),(1441,14295408774),(1443,108203030288100962167283753),(1444,10537312390),(1446,10537205893),(1447,11363446580124563382292),(1448,13208332683068834390054),(1449,1099002018432000148),(1450,3449175),(1451,314473646385412919117069566022),(1452,3449161),(1453,9445881522749001547998),(1455,9445881518900643741918),(1456,99136086640987943144570948),(1458,7708157486397745231605784581177376),(1460,37782510914157413711216669),(1463,12618144956902162448454),(1464,9445818460806594502829),(1465,1139531116677685405),(1466,3689691127350883926025),(1468,3800484190580992712745),(1469,732891939054749636707565772838),(1470,208915733127276),(1471,1531270608053510173),(1473,140750240481341),(1474,131956697178221),(1475,187475122028604),(1479,633901471333153050184327495884),(1480,140204578291884),(1481,3514697),(1482,105016045330589),(1483,140749300818077),(1484,4686035998007800332320),(1486,9187541525778134745284),(1488,8191322753158381486225),(1491,14021056788617746677780),(1492,4685909891720541683732),(1494,13909227868335211053076),(1495,631425591254555267487008948396),(1496,1031448024021835924),(1497,208924055150717),(1498,8855464086055177527368),(1499,4685909891720541372436),(1500,33854018585804027250196524),(1501,125357748035653),(1502,1711436586065436741),(1503,8892393620595224207441),(1506,99136086609449551411879944),(1507,8117364616987958976652),(1508,36573991008492346086596664),(1509,4612235516961259929620),(1510,117109935079476),(1511,140753662894237),(1512,217709342736460),(1513,12685000756),(1514,1878069769795043388),(1515,3481969),(1516,34156213156237183216386080),(1517,125355600846953),(1520,126033652947593186630729748),(1524,15385147554160190070813),(1525,13208337187766832341039),(1526,9731874868),(1528,34897455101276050864775675744620078784522104717370),(1529,4464621029776719159328),(1532,126457260597391),(1534,108312969494662),(1535,8117526762517597233299),(1536,140204444549172),(1538,6087988541010844491796),(1541,8892375595753301155976),(1543,139102516822173),(1544,4686035998005518393373),(1545,131956697145449),(1546,954848892909838389),(1551,1108007568553976006),(1552,2190757759251544524219286053765156),(1553,1098996520874180756),(1555,9445818464106941358256),(1558,136904297971784),(1559,1026930674324349033),(1561,8523409191831168762060),(1562,7379400237759766896661),(1563,1148555360108077278),(1564,125357748330601),(1565,139104932986932),(1566,86869942198359),(1569,62871669742810541799383092),(1571,563017031751270456),(1572,128452537766629506290098193),(1573,14093884496544566927454),(1574,563016480854794300),(1575,572025880273813564),(1576,140754200477909),(1578,1148553161084879025),(1579,74357793311820262300000297),(1580,16712114228),(1581,140202162569375),(1582,136905574064343),(1584,3121509),(1585,1607853794636169276),(1586,5172633493308612027649046307135638),(1587,9335151496718194425989),(1589,125907571646516),(1591,111225344864159680141066285),(1592,12685000861),(1593,4686035991410395021332),(1595,17114734644),(1596,1144037465621373086),(1597,1148557009375387855),(1598,38387490413869084560539692),(1599,124825428261900238379884582),(1600,116558702633013),(1601,4685900878472496381983),(1602,118211795378312),(1603,140202833838299),(1604,3800421139085892173844),(1605,13909227870534435774469),(1606,42540427933790804778730348264128422098),(1608,16712007905),(1609,314474553079777633937912414293),(1610,68010305438936717872816274),(1611,1531270608053706825),(1612,1585336894332985417),(1613,1878056575655550996),(1615,9003056068993060732965),(1616,5192928280497422868791362279571508),(1618,75564874335441879278280861),(1619,4686036011203080994878),(1620,1148550411030552748),(1623,8892321532763476041876),(1625,544992736160948244),(1626,8855464055267173736489),(1627,1035937873579024425),(1628,75564874335441878003196051),(1629,1098995421160743045),(1631,120960574365829),(1632,8855464099249048592480),(1634,3800484194429417726025),(1635,140749300924575),(1637,3449191),(1638,1139534415213011078),(1643,1085481869137510536),(1644,16980091054),(1646,117108525678728),(1647,1040453574143393942),(1651,16577634437),(1653,38387859393790403114426397),(1656,1148550411634589886),(1657,6653194911105790318808796435390481),(1658,139101040255119),(1660,860283745827127432),(1661,2271904729128305565936462770585606),(1664,15385147566807795408932),(1665,3136320334185749331972),(1671,136904567431337),(1672,140754200223957),(1673,77380661434362020106969276),(1674,12483698833),(1676,1720444883154198590),(1677,9445881521099398504638),(1678,116561655931021),(1679,14429708424),(1680,1585320401255530527),(1681,519972560685230348484481522552444562128940),(1682,37480722248671019093557292),(1683,186923084324884),(1685,1585336894333083680),(1687,127008023134343),(1689,11811676221),(1691,140204712845471),(1692,16711024712),(1694,38388007003775638369280070),(1695,1148536116574019785),(1696,1139527817807634633),(1698,1720444885033271343),(1700,33853944789819433645621292),(1701,1720444882952609823),(1702,38388006967742993730805780),(1703,13490184327),(1704,66498779337645890406162580),(1706,208915598377019),(1707,208915598368797),(1708,9408965508355497582782),(1709,1720444884831576111),(1712,206716307120229),(1713,1148550408748531871),(1714,1040453574143418569),(1715,74357424376962982666748052),(1716,77380661402831324217827543),(1717,1108007568553975958),(1718,126457259958377),(1719,9408979020803647135934),(1720,208915598286893),(1722,13208337187768711176199),(1723,13208337187768912715823),(1724,13134969046239419998249),(1725,1148555360644817055),(1726,9298163434072474353694),(1727,1085491219885859020),(1729,33853944789817235360546820),(1730,905309846831792274),(1731,17247993968),(1733,118210990063748),(1737,8449599695888791928980),(1738,122609975935006),(1740,114861087508177387602190381),(1741,140752589643984),(1742,37783396443444093468778516),(1744,1040449725718405270),(1745,11879186448),(1746,36574175444404036694376480),(1747,1720444884026376251),(1748,623995532539951397781544075412),(1751,6493825939826035982430),(1752,33853944789827131569438764),(1754,9445818460806795624557),(1755,208915598630972),(1756,186923084324932),(1757,139103053660317),(1758,1148553161084747948),(1759,9445881510652964200638),(1760,1148550411634450633),(1761,8560329699926614810760),(1763,73752887671172173986431108),(1764,1035953266741813289),(1765,8486204891529061244949),(1768,1824027674583752780),(1769,1783495277937418316),(1771,16174760113),(1773,9076798001593969721415),(1775,126035128889807458127224900),(1777,981902929958609095),(1780,208915598770267),(1781,70126110207819738898301060),(1783,8892375589155761168519),(1785,70126110207823587592184006),(1787,1720444885033402462),(1788,8117490733720443977873),(1793,107599010100150317097787465),(1801,140202431144134),(1802,42374132388109497791104689175079125030),(1803,23690420328),(1804,544992736026804256),(1808,16712081609),(1816,206716307038281),(1823,140203907670193),(1826,136904566972512),(1828,140204444524769),(1829,1013431426824708302),(1830,1540300897656692758),(1833,4686035996356855111709),(1835,206716307120201),(1836,4464621025928227135520),(1837,9933299845),(1838,10537279621),(1840,16980582646),(1842,9187514494832574906515),(1845,13208377720165357969481),(1846,14093884491596093440062),(1847,140754602655916),(1849,14429520007),(1851,1035937876733272169),(1852,1212551),(1854,140203907219615),(1855,30225949719762040749342724),(1861,1035953272043544681),(1863,1080990367828877417),(1866,1108003720128938134),(1869,1148557009576845532),(1870,140748159950993),(1872,93089354384378223936118804),(1876,17249017982),(1878,49187399129987718734578821521469390853),(1880,77380144848956865694474416),(1881,8191286718314182787217),(1882,1531279404348022804),(1886,136904298971356),(1889,11342684293),(1891,12987016787982039638033),(1893,9445881521099398504670),(1894,140202162692255),(1907,1108003719927685270),(1909,1098995421161300116),(1910,1148544913002610895),(1913,1108007568553951367),(1915,77380661380308926490812592),(1917,1044931881915957383),(1918,1139528917520589001),(1919,139102651064477),(1920,103365905580191),(1921,193528073035870),(1925,1031448024156020871),(1930,1153049059701104804),(1938,1135039063399170237),(1940,127008023060627),(1942,9150634525732254580777),(1944,1585320400987086877),(1946,544992735221399620),(1950,228706539601976),(1953,132504641413286),(1954,1153058410315161769),(1961,8560302672830822645896),(1962,4464575992129231691817),(1965,140754200338601),(1968,1819487788119474205),(1969,125359158239381),(1971,11363464597822077575188),(1974,1139543212715376797),(1975,1842018980395655174),(1977,123709689569481),(1979,1031444175731146949),(1981,87421107634311),(1982,135803981824147),(1983,1711436586065240093),(1984,1711437685778194461),(1985,1711436586065240109),(1986,12986944728737794744337),(1987,12986944728737324982289),(1989,15385147538217070116909),(1990,1032501536198000833635782402089),(1996,139102919499972),(2000,1153061705090981983),(2003,14093884498193632993367),(2009,1693419987928547369),(2012,69291202203611430998818861072796524585),(2014,11342610565),(2020,140753663148218),(2021,36573732668496475066900521),(2022,633901773527669423098173825172),(2025,1153060606586691772),(2026,92918531563652),(2027,108202919607636519910301769),(2029,1085491219550249117),(2031,544992736026689568),(2035,12618036865013211799574),(2039,15385147574503101579341),(2049,1080989268317249641),(2050,4464580493531580456989),(2051,711654512695975969),(2054,139103053717710),(2056,87421308944516),(2057,87421107634308),(2058,128104447385748),(2062,61147003104704681136616215439278194764),(2064,1040455223679312073),(2068,38386900045993434027507756),(2069,123709689569425),(2076,126459139006569),(2077,9371954918371362455710),(2085,111225344864159682557190192),(2087,140749300940957),(2093,71939646596761015184359593),(2096,12618144951404268740681),(2097,1148550411634647206),(2103,120960574890117),(2105,963883583378350217),(2109,1204360),(2111,136904567349449),(2112,140754200338633),(2114,13208765042928458195045),(2116,14295302277),(2121,1148557009174192318),(2122,15100870713),(2123,86321730224262),(2127,118208171507848),(2128,31131795439656287464644612),(2135,1711437685778645052),(2137,886468435344661454830715985993),(2139,1585336894333050960),(2140,12987079847173117632585),(2141,14295474326),(2146,10067517575),(2147,93091014622876103306788905),(2150,11363757331797856657444),(2151,14093884496543895789647),(2152,732891937652797084356793671688),(2153,1711436585125765173),(2155,14093884498193834369118),(2156,38388007003775639510040632),(2157,13577312605488242360365),(2158,1010270297401734464000242696237),(2159,1711436586065731661),(2160,1697925787183620173),(2163,8117454704923425013893),(2164,13208422760010325221414),(2166,99135754491495030974652433),(2167,117111478624413),(2170,13208337187768711503919),(2172,1585329197751713865),(2204,1148550411634647238),(2209,16980090908),(2213,1720444882952626235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bac7bb847b018d 0x2f3416a81c7099a 0x26aa029cbed110a 0x14c04e40578046) (w 0x2f4c68a88b904ee 0x134c095879901b6 0xc5c1908323000a 0x4cc73c8021002e)) (q (w 0x15c00240538d32 0x8404489ca8143 0x39e404140a7800a 0x29a063c1390212) (w 0x31c002802100ae 0x14e0138053014f 0x1022053c027014d 0x2c4c5d8858f003a))) (q (q (w 0x22140388067111a 0x15c4cf84a50272 0x840298357014e 0xc5c1908323000a) (w 0x3f5200ec027002e 0x27409c80fd0212 0x7401380050f82 0x324480a83ba8043)) (q (w 0x4ac07e899e80a7 0xc84269820d198e 0x31e78a8bd2814f 0x134c09580fd0139) (w 0x84c1b08a63000a 0x4e409980a7018e 0x28419080051cf2 0x9c00e802100a6)))) (q (q (q (w 0x31dc4c8401d802e 0x1405189ab0006 0x9e2518a2e8043 0x1e5c3a1852d1346) (w 0xa5c68a826f154e 0x2f4c38f83170606 0x26b41b083210686 0x841a1801d0c66)) (q (w 0x17a42d980170642 0x8600280211802 0xa029cc591631 0x31ac0f789ab0b52) (w 0x14c18b8321000a 0x21ec30689aa813b 0x14c4d4809d12ee 0xd0c1b0409d800a))) (q (q (w 0x2746eb80a18642 0x8600b83170042 0x2763068e191345 0x24ca050c0a1002d) (w 0x401c4b3894d032a 0x26ac04e89a8814f 0xc8c053899f0b76 0x345463b8977003a)) (q (w 0x1e5c2968317156e 0xd0c5e980a104de 0x27600b83210042 0x31e3b3845d0cb9) (w 0x240451688b7128a 0x268c067c72d11f2 0xc0c00289a90c1a 0x7431989ad0646))))) (q (q (q (q (w 0x26ac00b8bd304ae 0x2adc63b89770b76 0x107400b80a1062e 0xb4416a809d02e2) (w 0x28455b8d151942 0xc84010834318ee 0xa010c017062e 0x744d1409d8c1a)) (q (w 0x14dc2a48a2e8143 0x1405089af0e8a 0x8431989ad0606 0x245c4d740d9802e) (w 0xcd44d184d312ca 0x3643ff88b901b7 0x18cc4d68303000a 0x366010801d002e))) (q (q (w 0x26a415480db06c1 0x5c31989ad0606 0x1406c8021003a 0x298c7e440db8ffe) (w 0x5c18b83211352 0xc0c5cc40d981b2 0x26bc0028633135a 0x36405380211346)) (q (w 0x5c191801d01b6 0x24140ec812a8043 0xd14099811b036e 0x18cc4d6800509a6) (w 0x843d68bd306ae 0x183406740d9802e 0xc0c06c89771352 0x28431989ad0646)))) (q (q (q (w 0x1eb45e98257000a 0x1ea44d580170042 0x20444af40cf8042 0x28406789af128a) (w 0x18cc4d683230606 0x416c4e340a1802e 0x136c33b83950b9a 0x242c51580cd1426)) (q (w 0x45462787630bd2 0xc8418183450266 0x26b429b8745062e 0x33600280170c66) (w 0x114449684571885 0x22dc253819b216e 0x26744d28945134e 0x18442fd8607122a))) (q (q (w 0xc0c5cc8c4f0ec6 0x3344bb87450646 0x18cc4d6872b0f8a 0x28400b8021003a) (w 0x9a066c0050efa 0x1a64099811d013e 0x1429b87450606 0x18cc4d680210f7e)) (q (w 0x5c05080cd1356 0x4cc0f69010804f 0x31a04fc0a101e2 0x23e44808a2d116e) (w 0x95c0d7860d0e5a 0x8404f897717a6 0x5c1818633135a 0x251401389af000a)))))) (q (q (q (q (q (w 0x3aa44d580170646 0x744d18021004e 0x762a58064802f 0x1400b83690111) (w 0x843d389aa8043 0x9c62c89aa804f 0x126a013c9af0042 0x18d44bb899f16f2)) (q (w 0x146488d391352 0x265a032c01706d2 0x5c002806500ae 0x844d540578042) (w 0x62c18b8c948043 0x262c53183150326 0x353c09b863f008a 0x172c08081211232))) (q (q (w 0x3d402b800d0d56 0x1bec6488017020a 0x843e08c590e76 0x141d48056808b) (w 0x1140138c3d004e 0x25a2032c99d000a 0x42044bb8cb5027e 0x115c0328a85091a)) (q (w 0x29542f480450a52 0x186c64889ad0f82 0x15c35586790042 0x40426980270efa) (w 0x86002801706d2 0x25145608197176d 0x9e08080e11346 0x9c4b38d4d12c5)))) (q (q (q (w 0x353c4d7836901c2 0x140298c3b135a 0x3d400686ab0042 0x12013c017020a) (w 0x267c01385f710f6 0x9e4bb801706d2 0x26aa022cac1002d 0xa02bc3c51a72)) (q (w 0x25dc00280570bf6 0x5c1b4899f004e 0x15c81c85b2804f 0x31ac2e58005008a) (w 0x17cc0014057804e 0x2262d9800480cb 0x27b4029806f13e1 0x1403280890bd6))) (q (q (w 0x31ac1e2801706d2 0xda44cf8057004e 0x22e44964027802e 0x16cc4bb833d0972) (w 0x119c448847710ee 0x14e2fa839d1492 0x25dc4488c491265 0x279c2d98a491636)) (q (w 0x3841ce85f500a6 0x5c0108005008a 0x15e458850280a7 0x12ec58d8a8f125e) (w 0x14c4c689bf1366 0x11424f801701c2 0x14e0108005004e 0xd7452883351a45))))) (q (q (q (q (w 0xc2444585410c9e 0xea45e583030622 0x25344d98c731492 0x14c3a2884f1a9a) (w 0x127c00b810101c2 0x14013804508e6 0x10cc69140538042 0x193c8148b1114a2)) (q (w 0xc44184888b0a82 0xea42fa87b71796 0x26cc6398a49073a 0x127c3a28d4d129a) (w 0x355c418406588e6 0x10044bb828907e6 0x74c5eb891506ce 0x2bf4135852f0a6a))) (q (q (w 0x119c44b85f51122 0x279c4ac89bf1492 0x11cc24f87a900ca 0x5c08080e100a6) (w 0x1402280270042 0x106c38d8a6280a7 0x281c2a5896700cb 0x2784524888b1456)) (q (w 0x127c00b80e11752 0x34e41ce8021008a 0x279a037c00500a6 0x31640108ae118ee) (w 0x128c876408980a6 0x31dc2f48977126e 0xe7460080a31636 0x384524889110ee)))) (q (q (q (w 0x1140298d39002e 0x1bc0448005004e 0x25cc03289fe813f 0x28ac5038539013e) (w 0x1bc0448a491116 0x11424f801701c2 0x1960298d39000a 0x1ea44f08ba913fd)) (q (w 0x34e41ce80650f7e 0x8400b80e100a6 0xa029c005008a 0x26ea032ca0308fa) (w 0x14dc1ce87750006 0x222c24f84731752 0x6dc57f406f9492 0x3a3c7458e7700d6))) (q (q (w 0x26ec00680030bd2 0x5c07a8105000a 0x14c02280270b96 0x27b4152805c8113) (w 0x17bc4bb800d0012 0x3d408285fd0bf2 0x2a3c4588053004e 0x22464481151492)) (q (w 0x5c0708101008a 0x31dc004405d800a 0x45402e8003001a 0x22c403780651912) (w 0x4140708a49151e 0x172c00b80f50202 0x14c0028027008a 0x5744f140098112))))))) (q (q (q (q (q (q (w 0x11402980890012 0x27a2004c0050042 0x2bfc10e81b703ba 0x860358009054a) (w 0x8474782612005 0x1814308800d12ee 0x3d41b48105078a 0x24d2010c5e9002e)) (q (w 0x12ec1518a8f00ae 0x7744a789dd1df6 0x5c08080e1055e 0x1ac3408023093e) (w 0x9e002809d12ee 0x9c7478c6b13d1 0x26a404e85ff12ee 0x5c07a8105001a))) (q (q (w 0x9e00285e90012 0x3d0a022c009134d 0x368c5df405383ba 0x66c7d390b70c8e) (w 0x44e44d784f3176e 0x22c448a8bdb128a 0x222c5478afd14a2 0x17a4239804d1492)) (q (w 0xedc02989a30d56 0x8c00b810101c2 0x9e0138045000a 0x2672022c06b12ed) (w 0x4140068021004e 0x21ec4d5801701ea 0x5c1b4899f000a 0x3242002c0090292)))) (q (q (q (w 0x2638f87a90eda 0x2ed425d830f170d 0x2a141108c35128e 0x1c7c3d480051e8a) (w 0x2b9200bcd390d56 0x2e144d2876718c2 0x144bb8d390d56 0x167c13f8c208043)) (q (w 0x1d844d2884901ca 0xc343d4875b170a 0xb141618005060e 0x1407380ef0042) (w 0x5244bb85f70d56 0x5c4ce87a92102 0x2692010c49f1a72 0x12ec44888c915ca))) (q (q (w 0x25dc4ce90810042 0x127c0028d39002e 0x1e5a00bc1490f52 0x188c4af833d1286) (w 0x14b43d4877d0043 0x52424f88970a72 0x8844a74027802e 0x14e38f87a91e8a)) (q (w 0x15e38f87dd1351 0x2de44bb82211289 0x15e02b87a9134a 0x281c29685390041) (w 0x3b425d888b1456 0x127c002802700ae 0x5c0a487a90efa 0x17a45dd86ca8043))))) (q (q (q (q (w 0x268c6488e490ae6 0x21dc503852d078a 0x12ec44588911456 0xe7424f800501da) (w 0x9e01080170292 0x1e9c00486ed0bb5 0x3944a24009812e 0x9c4d1800900af)) (q (w 0x1ea400b83c50042 0x1ef456c89768013 0x248486b89a90936 0x281c44c889f1446) (w 0x269c4d780178a96 0x145cb895f133a 0x3244004849f012e 0x269c24f80168043))) (q (q (w 0x18c1694017812e 0x25dc49689a9004f 0x257c2d38e9d1462 0x269c4d7839d002e) (w 0x2404b8005133a 0x2514010827f1922 0x2564427894e802f 0x213c616402192a2)) (q (w 0xf1469c89af134e 0x268c0048097002e 0x269c2de89ae802f 0x352202ec009012e) (w 0x58c3af8f8315e6 0x257c5168fef1242 0x281c5e78899113e 0x127c4d389a9198a)))) (q (q (q (w 0x1744d785370e8a 0x5c0048097000a 0x53a02ec945133a 0x1f45098a2b115e) (w 0x4cc09c811514ae 0x298429b8d4d01c2 0x2404b8021135e 0xf1469c90810afe)) (q (w 0x2fa00bc01700ba 0x2a3c51688671512 0xe9448d84651ede 0x16f45ab8c4b1372) (w 0x3bc29b8745093e 0x26bc04b89a71a9a 0x237202ec009000a 0x3e0c64c8af32296))) (q (q (w 0x3fbc45789210ec6 0x2264515889f145a 0x1d1429b8b6f198a 0x34e44ff89f3073a) (w 0x127c002809700ba 0x268c00b87bf0012 0x31ca00bc0170f82 0x5c076830f093e)) (q (w 0x2600489af000a 0x5e08f83e720f5 0x69c18780ed0d0d 0x2a344a29081134a) (w 0x34e400289a7133a 0x17604b872b0f52 0x16e44bf8a610019 0x1bc400b805d0442)))))) (q (q (q (q (q (w 0x25c3d48b190e82 0x1aac00489a10e46 0x324c4d1405d9a72 0x269c4d28a5500cb) (w 0x1744d7809720fe 0x267400489a11a72 0x24d427a894e80bb 0x256427a893c80df)) (q (w 0x1be037870d1632 0x14e3d480530b71 0x119c0378151135e 0x1c8c00286ab02aa) (w 0x1741e280091342 0x27c40d3810e80df 0x27fc31a87dd12ee 0x244d08723000a))) (q (q (w 0x2d64679408980ba 0x25dc05385851166 0x15fc1f6863501ca 0x1d042f4870d08d2) (w 0xffc29686ed1af6 0x1c8c04b87a91632 0x1741e280091342 0x22c40768c9a813f)) (q (w 0x664110858512a6 0x27c4b685b913d6 0x1c341ff8d7b0a5a 0x2243d48b190dda) (w 0x1c8c04b800508d2 0x1741e280091342 0x15a037c92d00de 0x254a044c7a90552)))) (q (q (q (w 0x1ea404485b90442 0xf1400489a10e46 0x32044c9af00ba 0x25c7328a39218a) (w 0x27c72e8b32813f 0x1aac0aa805312b2 0x244d087230112 0x14e037805d078a)) (q (w 0x48c23387b316d1 0x2c142ed88f28113 0x2c6452e85b90dda 0xac04489ff0f52) (w 0x47c00680710272 0x1c8c3ad8097013e 0x544640805d078a 0x268403784b300a6))) (q (q (w 0x61a015c0050012 0x1c427d8cd7088e 0x8bc127800d1472 0x1bc458282f5002e) (w 0x2b343a0836306c2 0x320401587bf0552 0x14037805302a2 0x1c8c3ad84b3012e)) (q (w 0x2ea00bc0091342 0xa7c27d80cb088e 0x279a015c0710452 0x268a029c7c10f52) (w 0x1741e287230db6 0x5c0298acd012e 0x5e4d780091342 0x12fc20488d71289))))) (q (q (q (q (w 0x268c84a8245105e 0x1741e2800506d6 0x26843df863512ee 0x1d04355849b0012) (w 0x1aac24d40538f7e 0xc0c489876280df 0x368c56c83631192 0x1bc0d3810f134e)) (q (w 0x18d43a0897700a6 0x1404b86ab0f7e 0x14e00b874500ba 0x1f044d48065134d) (w 0x1c8c04b81e90b72 0x1741e280091342 0x12a032c053002e 0x25c0918d1f1cca))) (q (q (w 0x25c08f8e648097 0x259c52a896c80df 0x2332050c09712d6 0x3476180211b96) (w 0x143e08a550136 0x1bc00b877d012e 0x169400489a1078a 0x1924032897706d6)) (q (w 0x5544d1805d0c02 0x17400489a10e46 0x26a2010c0531352 0x38452d405380a6) (w 0x347c514873d07ce 0x27a44b5870d0246 0x268439180971372 0x119c00b80210012)))) (q (q (q (w 0x20a032c05d00a6 0x26e68f8a390bc2 0x25ac493828b004d 0x25c27183950136) (w 0x257a013c977078a 0x25a2013c0270246 0x24fa025c0490096 0x299c0448b331cba)) (q (w 0x14b40258027013e 0x244d0800500ca 0x5c0298021078a 0x26e44d3402780ba) (w 0x25c23380270a7e 0x5e029801700ba 0x1c34013cc5d1345 0x8400b8053934a))) (q (q (w 0x2682004c0091342 0x260048473039a 0x25c09183e71a3d 0x32343b840178e46) (w 0x176562838e8043 0x1dbc33882990755 0x33640e487ec80cb 0x1943b983290636)) (q (w 0x17426681071686 0x1d3c7ad80210a32 0x1cac0c88005100a 0x1be437a87b5039a) (w 0x1764d68e610e3e 0x26a44d185bd134d 0x2c4313899d135e 0x7344d0809700ba)))))))) (q (q (q (q (q (q (q (w 0x1c7c3da87410b6e 0x10c202ec9ad1cc2 0x1a41f8892d08ae 0x3df4006806d0762) (w 0x25c4d3871f135e 0x3d8c1f5813880cb 0x65c6a7895e80d3 0x1a47be8065001a)) (q (w 0x16dc4d089a3128a 0x266c3a085e9181e 0x2a144bb83c51a72 0x842028d410812) (w 0x1be402e8e21001e 0x6443da8e610dea 0x267c4d681cd0e56 0x244cf405d8012))) (q (q (w 0x81c6998a348013 0x17445186b71562 0x266c47a81cb0cf2 0x18e43878ab30df2) (w 0x14004800f0102 0x246c516875e80cb 0x1d1403289dd1f4e 0x22b4007867900ba)) (q (w 0x2431c88d51342 0x3e04877894e80cb 0x27747d3891b145a 0x23544d080650c92) (w 0x140078639115a 0x19633c800900ba 0x258449784a31f09 0x12f409c811d00f6)))) (q (q (q (w 0x2e744a390bb0206 0x28b445b86f71f02 0x246c4908a3f0c5e 0x16f429b8fa7136a) (w 0x19e43558009000a 0x174324864700ca 0x3e0453f894e80d3 0x14fc86b891b145a)) (q (w 0x2684024804b0952 0x24387800500d2 0x12602e864900ca 0x391402e86ab1709) (w 0x242c3af40498092 0x18bc4b4406980ba 0x4844b380a11922 0x26840358fa7026e))) (q (q (w 0x3dc08380d5001a 0x371a035c00900ba 0x47425689671a1e 0x3ef473c8133001a) (w 0x1382044c0090e1e 0x1c8c02584a9210a 0x1ac04485371342 0x14b458886ab0012)) (q (w 0x1240348a5121ae 0x1743a2867900ca 0x152c01389a08097 0x294486b804b0a7e) (w 0x24387804900d2 0x9a024c05d0e8a 0x203a013c0090e1e 0x257c280840914ae))))) (q (q (q (q (w 0x314475e88c719ce 0x26842a589a30f82 0x435c19a852d004e 0x9e004805d146a) (w 0x155c025c7610ec5 0x1402e875b0f82 0x1d1429689a30012 0x384129406580ba)) (q (w 0x45485d81330ec2 0xe747eb86e309ba 0x1944d19095185a 0x17dc33c80090eb6) (w 0x332c5aa89230fc6 0x25dc5118ae5123a 0x246c51687090092 0x1402e8745004e))) (q (q (w 0x19402989a080cb 0x9c48d8a2315ca 0x1244bb805d000a 0x2ab41c5800c804f) (w 0x42ec081806f024a 0x3e044d28945001e 0x435c0f5891b145a 0x12a446a801705c6)) (q (w 0x25dc004805d000a 0x2672029c0270092 0x7ac032c9a5001e 0x14c4d085370b7a) (w 0x1740248977004e 0x5c46a40278012 0x9c4d340178952 0x339c6e34027812e)))) (q (q (q (w 0x314437c870f0206 0x243df87410c4e 0x257c60889448093 0x12402e800500a7) (w 0x26a40138d39078a 0x9c4d44069804e 0x5e00b800880d7 0x188419a88871259)) (q (w 0x1efc29b89451ca6 0x5c4d0806b0092 0xf1402e800500d2 0x102200bc0271a72) (w 0x1a656786d10ac2 0x191c04384911259 0x2d441438e03039e 0x211c58888c91002))) (q (q (w 0x257c167883f108a 0x113c24d859f034e 0x102421584790ae6 0x3df4070800d00d2) (w 0x339c1c78dc714de 0x25144d18acf212a 0x1c3c00b800500ba 0x18d44bb83c50092)) (q (w 0x189c2f48c510df2 0x1efc68889a10e82 0x9c69c81490012 0x1d6c00280490ec2) (w 0x9c69c83c500ba 0x1260818b52802f 0x26bc01380171351 0x26004870f1632)))))) (q (q (q (q (q (w 0x3200bc30f0ecd 0x25da013cc851ce6 0x110436c405d8436 0x44e434783bf1c7e) (w 0x30da034c6130f5a 0x10242b582fb0dfa 0x1be1748da680d7 0x378a043cae90811)) (q (w 0xed42548efd01ae 0x25e15082548113 0x2ee204dc7ad15bd 0x1d44689409f8872) (w 0x28e27489a08143 0x140464386d10a85 0x30c0498a62814f 0x19c05283410326))) (q (q (w 0x3cc1958999001a 0x19c67c40bb8246 0x5b40b4831f1692 0x1de205fc095030a) (w 0x2f1c1ac40c78ffa 0x102404a80bf0656 0x25605d8b730ada 0x19c7bd81030a26)) (q (w 0xe2c0c080b080cf 0x1acc2648711001a 0x144c38a81d10206 0x19e04a80671342) (w 0x35a204ac63712ed 0x4341c440b18e4e 0x2fe2018af48177 0x2af2066c72511d1)))) (q (q (q (w 0x15ac1d740cf8e4e 0x35e03882ea81ab 0x1faa06cc2ff08e5 0x1d441b840db8e26) (w 0x3c62fb8b4681d7 0xaa07ac5f707e5 0x18145e4402b800e 0x3f60468ac681f3)) (q (w 0xc62080cb9502bd 0x1c9426a410584ba 0x42e1a185ce8213 0xafa086c4ed0811) (w 0xf841ba410f832e 0x2600489aa8223 0x82089c3a3086d 0x193c35840218e2a))) (q (q (w 0x47614c89768237 0x25da090c29b12ed 0xa8c4bb412b851e 0x51e1528976827f) (w 0x25da0a4c61912ed 0x187c4bb414b8c62 0x5563128976829b 0x25da0abc2a712ed)) (q (w 0xa4c4bb415b840e 0x57e148897682bb 0x25da0b3c20b12ed 0x1fc4bb407b80f6) (w 0x206040897680ff 0x25da03ac07512ed 0x7744bb417f83b6 0x60e0d989768303))))) (q (q (q (q (w 0x25da0c2c1b912ed 0x8244bb407980f2 0x62e10b8976830f 0x25da0c8c21512ed) (w 0x7a40f24195843a 0x6be0f481e08337 0x7120d8c1e90385 0x7a432141b383d2)) (q (w 0x6de0f4863c836b 0x145a041c1e90105 0x1aac24741b98d56 0xc3445590ae8377) (w 0x16fc12681b0837b 0xb9400241c18b8a 0x71604083f48387 0x2c4434290f50f01))) (q (q (w 0x51c07241c794a2 0xbd419941cb8f5a 0x6be13881ae839b 0x3ad20e8c6e30b61) (w 0x2a3c4478bd5058a 0x36640ac41d386d6 0x370a0acc2050402 0x2be456441d98916)) (q (w 0x288c0e884ba83b7 0x12d45d641d1951e 0x69c2f887331eaa 0x1bfc5fc82fc83bb) (w 0x64c0c786ed0dfa 0x1c9c2b7856918ca 0x1694425418f8246 0xa424e838f11e2)))) (q (q (q (w 0x5bc6a8882b0842 0x3372014c303060e 0x21408a801b00b6 0x5bc52082bd0576) (w 0x144451583030052 0x6e46983650206 0x42bc5c287190091 0x1c2447b83a90036)) (q (w 0x46439688f9145a 0x1ebc4d78745133a 0x1f0c4d487bb135a 0x20ac08b804b000a) (w 0xcdc5168a2b0e12 0x329c47c88f70672 0x1d14002854b0e5a 0x14744d4895f0232))) (q (q (w 0x26844ce89ad135e 0x1eec3e1857f07aa 0x182c627401b8f5e 0x12e03a90888053) (w 0x6c1ae83030051 0x152c0bb8e591346 0x28c4d68821066a 0x1cb447b8a5109a6)) (q (w 0x351410c8e4d0c16 0x10fc6a580a3135a 0x23dc5168a2b14a2 0x134c305872d11f2) (w 0xa64af899d0a96 0x45c00080611d59 0x19e426240859036 0x5be324873e822f))))))) (q (q (q (q (q (q (w 0x194a0f0c045004d 0x168c13a84450b5a 0xecc3948a9f0c2e 0x79623a83f083c7) (w 0x3eca0f4c16f11f1 0x181c172816f11f2 0x354709808683d7 0x7b637f8c64810f)) (q (w 0x7be28d83870991 0x2c82102cefd0811 0x81e0a485a3030a 0x308a104c44b07e1) (w 0x11409b420b8716 0x132465f8452841b 0x83e63c903b0996 0x8462718bf90325))) (q (q (w 0x6c20f0c00703c1 0x4740e442138d92 0x120210ac19500ba 0x78a10bc37d0c52) (w 0x1145a441e39e52 0x2dea099c133026e 0x23c01542198c0e 0x23e1838f668057)) (q (w 0x29946fb90f51075 0x1d142cf8c7d0f02 0x195c0d585b08437 0x6ae186865718c6) (w 0x29aa10ec1471675 0x149c43c421f8e4e 0x87c40f422185ca 0x3b45d68732844b)))) (q (q (q (w 0x8a60d382e50c0e 0x1a8a115caef1289 0x29dc65480470cc6 0x1c56884090aca) (w 0x11e36086bf0016 0x21a42eb83fb074d 0x1f2c37188491cfe 0x6945bf84c110de)) (q (w 0x23dc5d68a8f1622 0x21e4185830511f2 0x17ec07682e50442 0x8f612481c88443) (w 0x8fe34a8a370db1 0x20dc561841301b5 0x2a2c7e540db8cbe 0x184c06d4241834e))) (q (q (w 0x5fc32d40db90d6 0x2bc5234245829a 0x147c075900d0aca 0x9263758b5e815f) (w 0x93e05889810811 0x36fc08583490055 0x26044708409092a 0x42e2ad82271126)) (q (w 0x1022127c227049d 0x2604113c227019e 0x9563ab840884a7 0xccc05387870811) (w 0xd8c1b08acf05ea 0x29e0a3800501ca 0x51c43e8c271afd 0x95e34786c3029a))))) (q (q (q (q (w 0x1662130c6690dad 0x2b3c58542658abe 0x1b44406426b8b32 0x62c58e836084db) (w 0x9b40a6814706c6 0x2272136c26b159e 0x3dca137c1830cc6 0x29142cc85950a02)) (q (w 0x108c20442719102 0x9d63f28d9b0b36 0x93402381e70315 0x7dc2ad8ca916e2) (w 0x1b6434b8ef71d62 0x11e04a848b028e 0x11602280750019 0x62e123824d0b25))) (q (q (w 0x92c538804f0185 0x1ec0908593032a 0x4863788dda8187 0x79e4cf80031341) (w 0x24b44af8dbb00cd 0x3841f24067928a 0x34745ea84c10606 0x14f20fbca8f06ca)) (q (w 0x474737424788b2 0x1e8c072832b049b 0x9e60cb8fde84ef 0x26a44af8467128a) (w 0x26b469b82771346 0x1d8a140c99d1d1e 0x175c36e8cb30586 0xae41d083db006e)))) (q (q (q (w 0x2254123853317a2 0x268c4d4846721f2 0x2c4447c8a2d151e 0x240445b8b9311ee) (w 0xc1c41842858e5a 0x1b7433e87631f16 0xdc2eb85d90dca 0x100415c83a107b6)) (q (w 0x2254123853317a2 0x26a4142846721f2 0x23e45168a8f1346 0x22dc5c988f71622) (w 0x367201bc72d1202 0xdc002428581da 0xcf40c7895e806f 0x269a0c7c9450efa))) (q (q (w 0xa140c7899d006e 0xde1408e8f000a 0x6b41338eb51349 0x394002835b135a) (w 0x87c4d6418f8f5a 0x63e01b8147031e 0x2bf44808e31134d 0x25120c7c99d031e)) (q (w 0x39400285f9050a 0x269c4ce87ad028e 0x93a01bc18f006e 0x94c01b418f8f5e) (w 0x2e4433b8d58806f 0x9fc08e812b2096 0xdc4cf421f86b2 0xdc01f89a0806f)))))) (q (q (q (q (q (w 0xd0c3bb4037933e 0x1ebc072811d0256 0x298483d8d8a807f 0xa061618a4884a7) (w 0xa262b485710811 0xa3e5478a2d174d 0x2045a68b330265 0x386429680ea8523)) (q (w 0x257c1428197135a 0x347c14889451346 0xdc4d485f30102 0x269c4d485f303ce) (w 0x34fc2968b268527 0x26b424e85870f46 0x257c1428b7f032e 0x23e454789451346))) (q (q (w 0x1cb414ac901116e 0x20468f82930b52 0x16a40f380370522 0x93c4d042918526) (w 0x93e14887af0046 0x1c4c05880a10811 0x79a148c7a30a3e 0x4fc1ac4293941a)) (q (w 0x4fc03f8592852f 0x267c127800480ff 0x10242b28dbc849f 0x51c77b82170306) (w 0xa6639387ad012a 0x23e422b8db503a1 0x40e44d2872d1fbe 0x257c0cf81970532)))) (q (q (q (w 0x2b6c2c981ad128a 0x2544d1808101ca 0x93c3d68147006e 0x6b43b08c0483a3) (w 0xa6604080e50b26 0x7444d08473009a 0x1eb40a38037012a 0x11c28241d1849e)) (q (w 0x93c3d6803703a2 0x9ea01bc005133e 0x13c2ef85e3077a 0x13e08c81e6808f) (w 0x5540e283850c89 0x74624281810766 0xecc0aa8081010d 0x2eec6268f34810f))) (q (q (w 0x65c57b424f9872 0x34dc0d6894512be 0x2eec4d6846704ee 0x2f6213dc9a9133a) (w 0x257c33b827f032e 0x2dc849835b128a 0x1e8c13b8d3704ce 0x4644d6827b08ce)) (q (w 0x268c01b89a9133a 0x3e41608a1884cf 0x26a45c289a5049e 0x1f7c10f40f9933a) (w 0x39210fc7890f16 0x1a74638821f049a 0x137c09b421f806e 0x4740b38b910f36))))) (q (q (q (q (w 0x385c0a7416786b2 0x5241a183490186 0x31c40b3424f806e 0x1c942ef85dd02fe) (w 0x168c0a4824f043e 0x464142894501f2 0x99c01b89a9133a 0x36ec29141679346)) (q (w 0x3ac74d80a10aca 0x1e8c06680b70e26 0xdc04381668143 0x59c23989a082cf) (w 0x24b40cc8a94843f 0x6542f1813f072a 0x20a453e424f8a72 0x127c2368199164a))) (q (q (w 0x30c1a142678a72 0x31c4133892d052e 0x1c940b8824f02fe 0x32e400640c3893e) (w 0xedc5c8822f18e2 0x178c08e812b030a 0x168c392819500ba 0xadc1cf800c80bb)) (q (w 0x2e441178ca507de 0x31c41ac811d02b6 0x257c02e818102fe 0x2043be80c3067a) (w 0x1fc496405d8b46 0x1f84458819f0a06 0x6b43b08945051e 0x13c2f48c1300ba)))) (q (q (q (w 0x268c4d089a903ce 0x87c3ad8167006e 0x1eb423f806a809f 0x1a461c405d8d1e) (w 0x26b44d080030532 0x1eb439b8c2700ba 0x13c0a3814d0d1e 0x21c085404f806e)) (q (w 0x13c28287af04ae 0x5fc0ca404f806e 0x79a035c14d02ba 0x309c02e40879872) (w 0x51c3d6868f029a 0x267c02780048187 0x2ac0af827c809f 0x56e34e817f069a))) (q (q (w 0x26741488ad91349 0x576296810f2286 0x26920afc3a112e9 0x267407581678482) (w 0xb9439a88f91446 0x574027860d009e 0x183439a88f91446 0x37ca0aec04f05ca)) (q (w 0x6dc20183ad088a 0x1cac0758b2716b6 0x3ae3d18727009e 0x1f424181b707f1) (w 0x450c49682911fa6 0x1e8c05884090f46 0x14b42b5810f1d8e 0x22dc395815d01d6))))))))) (q (q (q (q (q (q (q (q (w 0xb9430687351202 0x269c69b895f009e 0x2c64d4804d1342 0x91c29982b917a1) (w 0x26b487c889502be 0x240445b8b93145a 0x183439a88f9151e 0x2c44ce804f05ca)) (q (w 0x53c03e82528163 0x1cd448088b7052a 0x5c402782e50c1a 0x7b452640b18162) (w 0xcf4393895f0246 0x2c43be8d950efa 0x21ba058c9a70526 0x2c44d440eb81ce))) (q (q (w 0x14140c780b19346 0x3ee47e640b18162 0x33411489451b76 0x2dc05087a3134a) (w 0x183439a88f90162 0xbca050c04f05ca 0xa0c4768641060e 0x17c5e280430406)) (q (w 0x2f4447182b90182 0x5ec29981751072 0x2e4c4818825048e 0x2a3c44a88ff17ae) (w 0x22dc87c88f9145a 0x119c11887351202 0x35a05bc60d05ca 0x294117800d037e)))) (q (q (q (w 0x48c18981930156 0x2dc19e895f0f92 0x3e40fb846b125a 0x23e42e5877d133a) (w 0x1c944d1860d0e6a 0x26b412889450162 0x29602782e50142 0x316c2048073029d)) (q (w 0xecc70980d511c2 0x1cd448088b7014a 0x13c05882e50c1a 0xdf46ef89a480e7) (w 0x267422b86a106ca 0x159487c85830812 0x26b4039852d0ad6 0x23e405889a30142))) (q (q (w 0x183439a8901116e 0xf6a039c04f05ca 0x17e22d805f0736 0x2861838749188d) (w 0x42a039c0731351 0x1cc05887af118a 0x26a4027809d1342 0x1d5c6194073800a)) (q (w 0x1cc4cf409d8dfe 0x3bc00c8be080e7 0x6639888f9034a 0x1594087822b0811) (w 0x26846b78c7b0a5a 0x13c172847300e6 0x2682052c9a3135a 0x1aac3be8473163e))))) (q (q (q (q (w 0x2ecc1af40ab80e6 0x36c2058ce3f1a36 0x10440d08d83048e 0x2f546db876705da) (w 0x22dc47c8a2d1916 0x7c44a240b79202 0x1c9c3be895f1b2a 0x18c0ce858c8183)) (q (w 0x360c26040cd87a2 0x2946ca40d5914a 0x26b46b780ab0efa 0x2dd42eb40a580e6) (w 0x130436f86e3177a 0x80c70a82c50976 0x284424821903fa 0x209417280eb0032))) (q (q (w 0x23e45168a8f1206 0x269c39688f71622 0x140398cf1009e 0x35206bc0a50e4e) (w 0x2dc16284c107a2 0x212410c81fd0406 0x240c41280190142 0x1cd447c8a8f01d6)) (q (w 0x160c4d38d9505ca 0xb9439a8901116e 0x1cc355877d0a5a 0x23e451680b1009e) (w 0x1eb402782e50e6a 0x35c4d1800500e6 0x36ec3334019814a 0x26941148ca9128a)))) (q (q (q (w 0x1cc0278c7b044a 0x43c4a240b18156 0x1594204833d15de 0xb943be80b10a5a) (w 0x26b463d804f0156 0x2c64d180ab80e6 0xa8482740d58032 0x1eb46548347128a)) (q (w 0x1cc02782e504a2 0x315413040d7800a 0x1cc2c184570686 0x1e3c3c6852d0e4e) (w 0x3e62b2856b0812 0x22cc58181c30e69 0x268c02780d701f2 0x6ba00cc01901aa))) (q (q (w 0x268206ad06309ee 0x29200cc0030032 0x2ae00189a10156 0x684055830d05d9) (w 0x13c172873511f2 0x6600c89a3000a 0x1eac4c088c5044d 0x260404e40ab80e6)) (q (w 0x2ac3d5855b1d96 0xc04ec9a100e6 0x6a402740198032 0x346c22482548157) (w 0x1eb46788dc12272 0x269206bc99d134a 0x2ac06bc0d701aa 0x64303861100e6)))))) (q (q (q (q (q (w 0x198402e4019809e 0x1eb45c180b680bb 0x9fc03986ab0182 0x3e602782e50032) (w 0x802085c3071aa9 0x3fbc25b82c516ea 0x43a45f586e30976 0x2c4448188250baa)) (q (w 0x23e454780eb11ee 0x97412c82e50e6a 0x348422f883881d7 0xa340cc8b650b1a) (w 0x30405b80eb162e 0xa1403986ab134e 0x35c45478901116e 0x23e4516810b0032))) (q (q (w 0x2de02782e50e6a 0x1ba2052c0b10149 0xb944d3859f03ba 0xbb45d6875d057a) (w 0x1cd40d388f91a02 0x1402782e5016e 0xc4d080a51346 0x2944d040ab8156)) (q (w 0x169407c40a58006 0xb94142873501aa 0xc02780a51342 0x9a2058c0730156) (w 0x1a3c30980b100ba 0xc03989a10156 0x1b4c30e899c80bb 0x69c68086470f5a)))) (q (q (q (w 0x1cd447c89a503a6 0x2ac347827f05ca 0x1cc0278019014a 0x664d1800500ba) (w 0x184405580d700e5 0x6602780190c0e 0x267c00c80230139 0x307c779802c8033)) (q (w 0x1382016c4a90e4e 0x1c9c77e879d0112 0x1e8c4eb404f8952 0x4e202ec4a9135a) (w 0x13945a1811f008a 0x64254872703c2 0x52c0c2859280e7 0x3bb4633407980f2))) (q (q (w 0x22638a84a911c2 0x2761118db121a5 0x3bcc60f805d0781 0x17600c84a90e4e) (w 0x1bb465d8b4d1b51 0x47c0068107005a 0x12a477980cf09ca 0x12e4496402d8e4e)) (q (w 0xd0c27d89a9133a 0x47c0068395005a 0x1cbc4808b9309ca 0x12a4779819b18ae) (w 0x307c5fc807305ca 0x1743ad87270032 0x2e1435a402d9346 0xd0c3cd8677135a))))) (q (q (q (q (w 0x115c20b84970056 0x6dc37683f91352 0x41bc4cd838300ee 0xb434d804f001e) (w 0x315c39788ff17ae 0x3bcc08f819b001a 0x1c9c3958ecd09ca 0x1cc17280190952)) (q (w 0x13e38c820a805b 0x26744d281e909cd 0x1760fd82e51352 0x41c0278089135a) (w 0xb46b2807311c2 0x3cb411f402d8032 0x11fc59140898782 0x2243478eed0492))) (q (q (w 0x13c3d68dbd0542 0x3bcc08f800d020e 0x1c9c3958c1f09ca 0xb403980190952) (w 0x269c53289a48113 0x1eb44cd82490cee 0x23dc588811f001a 0x13846e483950e5e)) (q (w 0x35940078d6b1de6 0xb9425487270112 0x1400c802d00e6 0x1ab466689ac805b) (w 0x22600c802d0952 0x26a43b087ab0aad 0x13c4d2816f144e 0x5447d800d020e)))) (q (q (q (w 0x3cf43ad84a90d5a 0x22400c802d002a 0x267400280730c22 0x5600c802d003e) (w 0x37e2010c0af0041 0x1e8c010402d8206 0x12a43a886650a32 0x1ce64283e88043)) (q (w 0x102400c80211359 0x22600a856b0aca 0x2cc2052cf771b25 0x3862055d0bb0176) (w 0x156c4d180af8a5a 0x2ec01340b1802a 0x65c496894500f6 0x365408c80b10332))) (q (q (w 0x156c00c877d1346 0xf1400a85650ad6 0x401c03d8072804f 0x7840728e1900e7) (w 0x268c2b7852d0032 0xf146b680150ab6 0x9c06187ad028e 0x542ad89a2804f)) (q (w 0x12a41b48eea8163 0x844fe40b7894a 0x102429680191b4a 0x30600a856b0aca) (w 0x13241818f8d13dd 0x2b9c081802d014a 0x3e1c0cb893b12ae 0x14b43be80211afa))))))) (q (q (q (q (q (q (w 0x3042b585650812 0x22dc47c80150032 0x184417287351202 0x14b42c34021804e) (w 0x1cd448088b7002a 0xb6013861105ca 0x2b9c08180a500b9 0xf1400a85650ad6)) (q (w 0x8600c8021004e 0x25b202ed0f912a5 0x172052c19721f2 0x22dc01680a50042) (w 0x184417287351202 0x54296856f004e 0x15942048019016e 0x31c2010c0150ad6))) (q (q (w 0x354420f86ed0f26 0x1eb408184c91dd6 0x179c28d8103082a 0x6425487270efa) (w 0x542b585650812 0x2dc0168021078a 0x15ac2b284090032 0x542ad89a3002a)) (q (w 0x2540408c0a8043 0x41bc26f8208804f 0x844ce402d89ae 0x3214016800c8043) (w 0x2ac010837b0102 0x10242ad801903c2 0x1d6c00a856b0aca 0x2fc45e402d8112)))) (q (q (q (w 0x2bc00a405d996e 0x3c6e08dc88113 0x22430689a900ba 0x15ac2b284090032) (w 0x2d02016c02d002a 0x137c06281310122 0x1f424183f1076a 0x841bd8a53200e)) (q (w 0x1594204856f0032 0x2c401680150ad6 0x86233858c802b 0xb65be8f831b61) (w 0x26a202ec015135d 0x425a044c99d17e6 0x14cc5e882b90066 0x144056810c8123))) (q (q (w 0x234599809112e6 0x55c24480cb0192 0x11a422c893d00f6 0x542698fdf08ae) (w 0x22dc52588f9151e 0x22dc2c3872d1202 0x544e7872d1202 0x1ee410e40518112)) (q (w 0x1b7c01689ad0123 0x2a3c3558eb50976 0x14ec39688f9145a 0x2ccc0468cd6812b) (w 0x29684f812f124e 0x3cc0a085210171 0x1d402289271666 0x25407080a500f6))))) (q (q (q (q (w 0x374c15c80330122 0x34ac47c8a8f0afe 0x1cb448088b71496 0x11a422b853b0a5a) (w 0x144044853f1fbe 0x5846c3836280a3 0x335c0468b33025e 0x51c048893b00f6)) (q (w 0x1442c340758d56 0x267c3968901116e 0x22c4af4051933a 0x1d140e9802c812b) (w 0x14ec39688f9145a 0x2544d6402d8a62 0x292c355802d0a7e 0x1743968901116e))) (q (q (w 0x33d41b140958112 0x55c3dc80c91572 0x2542c340a580f6 0x2563968901116e) (w 0x273429f808b12c5 0x1cb447c8a2d1f02 0x2ae4a48015139e 0x115c23480a51261)) (q (w 0x240445b80ab0b16 0x23e45168f81139a 0x252400a89cf0e5a 0x2560288089012a) (w 0x26f429f808b12c1 0x26fc4a382851c32 0x22402880951362 0xf0c5a44051802a)))) (q (q (q (w 0x1bec275408981c2 0x12c40a0839501be 0x48c02d804507b6 0x160429f895f213e) (w 0x36bc03a40958a5a 0x115c23484d9028e 0x2a3c04480950b06 0x22dc64c8b9311f2)) (q (w 0x14402e872d1202 0x327a03ac99f133a 0x269c16685a30292 0x407457c86791ec2) (w 0x22c6e887131352 0x1b7c1b283671776 0x130475a89ad0dce 0x6b44af828516fe))) (q (q (w 0x240c3f1899d128a 0x23dc52888f9151e 0x14ec39688ff17ae 0x1742c0853f0a62) (w 0x26a2044c05100ea 0x26b44af84670116 0x251414281970b06 0x240445b8089133a)) (q (w 0x267c02880750e5a 0x25c68e85c280a3 0x1d678086630306 0xcd4059853f12be) (w 0x26b41228c7106b2 0x51c04887290b46 0x17a461c81191ada 0x3c0a044c05d00a2)))))) (q (q (q (q (q (w 0x248403d80c9116e 0x14fc0cc8a11125a 0x1ca42f4895f008e 0x35b42d1811914be) (w 0xd6419a80751872 0x168c4d6824518e2 0x35b40a380910e52 0x1742f48c390232)) (q (w 0x36a023c08900a2 0x24b203ac9ad1b0e 0x164c1e7807b09ea 0x24440cf8aa10982) (w 0x1d47c0830f0fc2 0x25140d6860b028e 0x267461c81191ada 0x144023805d0bd2))) (q (q (w 0x340c25b4047933e 0xf74205839900c2 0xbc1b2838d07a6 0x20f2028c5c10b7e) (w 0x1d346d382ef0a62 0xdb42da8d251a06 0x17540f983dd06ce 0x191c028859d1cd6)) (q (w 0x3d439c81a321b6 0x23e4547815f0cf2 0x2e4c47b8a511622 0x1cd447f8bd71202) (w 0x269c23385a505ca 0x6d44d48713008e 0x267402e872b008e 0x2fc487c4051935a)))) (q (q (q (w 0x32644d4874508ce 0x240445b88f714a2 0x13c439a88ff17ae 0x2674030c2e50142) (w 0x146023805d00a2 0x269c4d28bbb1ea9 0x1be03788508113 0x14602380510111)) (q (w 0x240445b853f0b05 0x24623382e50e6a 0x2560ce880b0801 0xcd42c680391a32) (w 0x48c215856d1d66 0x24b4048895f00ce 0x23dc52888f9151e 0x1cd448088b71726))) (q (q (w 0x172c269804705ca 0x119c02e815100a2 0x23fc5eb84670376 0x24045c98903104a) (w 0x19e02382e50e6a 0x11c03380611359 0x1864ce89a900ba 0x23e44d281a70f61)) (q (w 0x11c172873500c2 0xc140ed4061933a 0x1a4436f84a10072 0x3b47508b7f1932) (w 0x26bc4a28467151e 0x23e448187e3002a 0x22dc5c988f714a2 0x1cd447f8bd71202))))) (q (q (q (q (w 0x172c269804705ca 0x26744d4806100a2 0xcac43583628073 0x14635589ad1b0e) (w 0x4464b86e3038d 0x1443a2813b005a 0x2a3c4d3808915b2 0x294447c8a2d1446)) (q (w 0x1cd448088b711ee 0x59a008c2e50d56 0x1d92016c6ab00ea 0x14b455781230242) (w 0x7dc4af89a50c8e 0x8b40e984f10276 0x44394802d0eb6 0x23e45168a230afe))) (q (q (w 0x240445b88f714a2 0x1aac02382e50e6a 0x223a008c05d0072 0x444ce402d834e) (w 0x67c18185aa8023 0x1a444d6805186ca 0x269414284c1175a 0x23e45478945035a)) (q (w 0x1cd447c802d0e6a 0x11c01c801105ca 0x26d402889bc805b 0xa142608bad0d22) (w 0xb44a38c350452 0x23e454780390022 0x4602382e50e6a 0xb616482390595)))) (q (q (q (w 0x51201cc1490b81 0x1462578b0f0dea 0x5a2030c30d0fa9 0x3ec0a08bff0202) (w 0x154c2ac88e680cf 0x2263e1890680eb 0x20aa048c7c310fd 0x19ca04bc307061a)) (q (w 0x52c03c85c310c2 0x2861d98a9080f3 0x4dc51480f70089 0x41c02740a58246) (w 0x2aec03b8212809f 0x2d32055c629042e 0x4cc08f8b33008a 0x14ac23a8df2815f))) (q (q (w 0xc52058c61d0806 0x80a059cb97023a 0x1d205bc1cf020a 0x84203ac5591c96) (w 0x1c6401c40b9866a 0x4ac63840398b46 0x9ca059cb970166 0x2fe392832d0dfa)) (q (w 0x1aec4e0867b03e9 0x5240e440c18d7a 0xc9c0bf8191032a 0x30e09f829718e2) (w 0x133c0b4832711a1 0x3160a084ad17fe 0x1a3c5d7818b0da5 0x4ba064c7ad028e)))))))) (q (q (q (q (q (w 0x17f463f40cb808a 0x1f9c5738cae819f 0x2d0c09c40d59ac6 0x36e106895a81af) (w 0x1e206fc7af04e1 0x52c1c281851ea6 0x14342438a2080f3 0x166c2aa902a81cb)) (q (w 0x428486340eb8b2a 0x3ce11a8c6e81db 0x3d633f853b0efd 0x3de14190d10fe9) (w 0x35dc08d8d9909a1 0x20e4060883310be 0x4e1ed801317a2 0xb3a060c729134d))) (q (q (w 0x3cc0048b4f0476 0x1f8c03788c081e7 0x3e647b8a511206 0x2692079c67901e5) (w 0x29a201cc9a70072 0x27e42b8ca7013e 0x3ee0bb8179194d 0x23ac33f8d271591)) (q (w 0x24047883100b2 0x23e1c0800880b3 0x212c02f88fd0dd1 0xc1c04b82bd10ba) (w 0x1f8c0b58059011e 0x2e4c47b8a511206 0x22543a287091202 0x23e40688a8f145a)))) (q (q (q (w 0x16600482e509ce 0x3dc8148857194d 0x240c41280d308c6 0x24045c988f714a2) (w 0x23e451687450e12 0x17e00482e509ce 0x274a047c05d1341 0x42ba04bc9f9002a)) (q (w 0x267a068c30d0cae 0x69c0ac40118022 0x1a1419c8a6881a7 0x28e05189ac81ef) (w 0xf4a080c59f0355 0x2dba082c4610ba2 0x1fc2083c7451026 0x356c10c826304be))) (q (q (w 0x23dc5288903104a 0x1d1400482e50e5e 0x23e4516810a821b 0x1844172872f0217) (w 0x3ec0ce411b8012 0xe5c40384db00c6 0x161c5dc87d907be 0x3e0429b8fa70236)) (q (w 0x28ac47c8a2d15e6 0x22dc5c988f714a2 0x24308872d1202 0x2bcc08d8b1681f7) (w 0x184439688f714a2 0x2dc56441218012 0xb94238809d00c6 0x27600486111a7a))))) (q (q (w 0x2740d390cd0435 0x44c69e88390242 0x209400182e50f0a 0x23e451689030fc6) (w 0x23dc5288b111456 0x184439689011726 0x10b204ec39d0012 0xc6a481531bd2)) (w 0x2c4451588f9145a 0x1cb44808b9311ee 0x20c4433839d0012 0x16f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,52),(4,120),(7,15369674953),(8,64987585124560023898038325),(9,1280748871088730830450366415636069375235512273359590296247751542349877),(10,17114521721),(11,1711436585125715997),(12,17114497145),(13,1157548813655277726),(14,314474553079777633937241112607),(15,123709488275657),(16,1585329197751541792),(17,123703179010133),(18,66498447197157976588894352),(19,1085484621943611432),(20,7379409268052054646871),(21,95118360191109),(22,6247289186097105197868864478871572),(26,113945095813304383760269319),(27,1148544363044741160),(28,8707822559678337679400),(29,139102516093015),(30,132506252288040),(31,140202833322024),(34,9799016488),(35,64987585124560023427915816),(36,134155519828125),(37,14295277608),(38,16979255381),(39,125908511531141),(40,8302021239695863947414),(41,5829873758661465874485),(43,140754602557468),(44,21104030014091880654475490114912198687),(46,14429438073),(47,21104030014091880101019116461759995934),(48,93091900048575593051398164),(50,14295007304),(51,66498779107938667360051345),(52,9408924972111030304968),(53,1085494515534463016),(55,945824577984091254276399398940),(57,532378598022481759718053576737),(58,8449622218285310992597),(60,623994323798630742484820467752),(61,9731907624),(63,1044945625475588136),(64,13490004008),(65,7379346223155702169641),(66,4427163477369822004621706025789400415526527007),(67,1026938377013362809),(68,132506252402901),(69,16980517023),(71,8456708182),(72,132506252402845),(74,27203708975696370756452368),(75,1035897191648772182),(77,1148550408748531884),(78,2576175538527306859252130066563113),(79,172884214037719770796395176050813032562718),(80,8560329705424642711685),(81,14362312825),(82,118211795476520),(83,77380661429853471402270760),(84,16980386007),(85,628946386224138671991023902761),(87,14429691944),(88,74357830277391298296619206),(89,140748159950888),(91,170159794762035865208130035590133960785964),(92,69521425950593786305495103),(93,981901830580838533),(94,124825760307802113252712527),(95,631419243692944934043598971023),(96,16577650790),(97,571985727919208117755611357224),(98,604181237950373512817998454928),(99,626471413061293559543624073380),(100,631425591254555267487008620584),(101,82473305391144),(102,7140121263267161029328209719820297),(103,124825391327875845083963430),(104,14020097521898190446637),(105,34714633822169376651969385850689376701633978826760),(106,77077913290446223285919892),(107,14295302278),(108,38387158345452511361024053),(109,14295416872),(110,38388007003775639711572030),(111,140202833780937),(114,1148541614333468817),(117,1153061707440685201),(118,51177367175990461118065324582647422980),(120,13208377720165357707305),(121,61150735102734980838343072507943559188),(122,14093884496544566878287),(123,38388007003775087203967007),(124,4203863353970683437306824366821555446132932614),(125,21104030011615395928536488712685846569),(126,66801010639403517983391877),(128,37783433336942139713953837),(130,7708127775836175193176282562609212),(131,517286028463942902095099941372808049106989),(132,631419546256495281921452195974),(133,207266330927157),(134,38388006927212793825714217),(135,4464548966682371285021),(136,584378126589241337263773245580),(137,15237582630763155349583),(139,38388007003780587916345400),(140,131954818097257),(141,562990089555583017),(142,11879686184),(148,999917328266420359),(149,11879702568),(150,138003139313814),(157,4259959620605676836575332649299982352187465784),(158,628947897159989211547749826710),(159,11879456808),(161,8191151593282797183118),(163,16174686248),(164,128108608659496),(166,132506789404712),(170,128108608430120),(173,9408879905323732836392),(177,1720444883153936415),(178,1085494518890438791),(183,126035128889807458126962729),(185,38388007003771790615314463),(189,106389936706580898015338527),(190,63477857651019558896096098023565983775),(191,127005338427432),(192,127004801294376),(195,91820295004200),(198,1108003719524982943),(202,1044931881714384936),(212,126451958226985),(214,85767611654165),(216,774709854475821097),(217,1026915284113858601),(219,9150666052579048063017),(220,4103783616181501415114183365229335972248100881),(222,63144333707500737604900868786582003720),(224,604184865318429929678664278057),(226,1044945627757707304),(227,124826276897701520571383855),(229,140203907063848),(230,9298019304593834606645),(232,1040457422434017320),(234,2140029502325107515398),(235,14093884489946221633567),(236,72846340961486832418758792),(239,1148538315798208669),(240,118211795279912),(241,9372026980363983839433),(242,8892262999165077323912),(243,117661972242536),(245,4612231016111485132841),(247,1031441426414805140),(252,99139185842619912226086985),(255,1098998719897116820),(258,9335034404227595747529),(259,1040457422299242536),(263,42207532678107937508605282399768707209),(266,70126110000618417481490472),(272,20106662772050031598192298704307986438),(276,4464566976132877197341),(278,38388007003775639711555615),(281,911231467998003576728762228781),(283,37480832969660160073408558),(286,1026924629963341877),(289,132506252460233),(290,9076883578784056729640),(294,1153061704957304872),(301,124826276857169123925016614),(306,1153061707440586959),(309,1153054010859307221),(310,633902075796031328452225564712),(311,8892371100950303449128),(313,609136323133382041685091147919),(314,9445800442560465469641),(316,4464580493530640932893),(320,12544177830023414620213),(322,4612231011162609066013),(323,13134568225872583925796),(324,77076548127786034296701073),(331,104466222293032),(355,93091900048575593386975273),(363,108202919607636519171989542),(368,4259929638372505559577604093013725535137021996),(371,1022627332334852472087108960296),(376,1697919188435976265),(413,1040449725718405255),(414,12818825246),(415,6247130727656345772873487743090694),(424,9445872513900345131069),(444,959340392741060624),(447,1040453574142902404),(483,109959283810345),(484,3136266277243238670357),(492,12101960385858816737288),(518,1585399016740077641),(519,114860939934234693262360653),(521,1139543212245459132),(535,1720444885033164879),(554,15385147538217069944852),(568,3657474676341395199519452376469016105456287760),(585,594278926082371301625245606023),(593,1080973871396167761),(625,122060220711062),(631,120960574849181),(632,4686036011203349512248),(633,208924256993388),(643,38387453493361539004235796),(644,15385147569556574478396),(649,16980295892),(650,1144019321397559454),(654,117661972242528),(689,1153061707440586911),(699,1071984270166769830),(702,68010268689594547875405981),(713,1044931881580167208),(715,9335137987018555121821),(784,38388006895683748143276049),(802,1040449724912550020),(805,34156176249234388490338350),(848,1040449725382860996),(850,38387859348748909282582550),(852,633902075796053850299794325710),(860,13208364209916567396390),(872,1153045214363558047),(900,14020088513050473570349),(912,8560302679977648242821),(924,111225344864155832655675433),(937,1153054010859233439),(944,138548934582325),(948,206716307021897),(954,1022576860456655824562393112658),(962,12618144960200965808201),(968,1585336894332592157),(971,1153061708313116862),(976,1153061708514468053),(999,218254266122244),(1003,15385071003414905397316),(1009,3547445),(1028,3318049),(1035,62645041934857467277418163357233053744),(1038,125908847075461),(1041,36573843218337834285170696),(1042,3547433),(1045,217707194990636),(1049,30226466282644251840389124),(1050,216060075294796),(1060,31131979875570177766735876),(1066,945894393560867997995703713862),(1067,283758665448914974),(1074,3318085),(1078,3318097),(1082,67103315804720627518144646),(1086,9408924972660920287408),(1092,9335097462319832735945),(1104,1013432526134952140),(1115,3514721),(1120,6247130727656345772875137815838726),(1136,127008492937348),(1141,4686036011203483730014),(1143,110511455912069),(1156,32946549349750620708782124),(1159,123709488152735),(1172,118211393142943),(1213,12987016787981838770249),(1220,1540298698364862486),(1223,107601666449312979251273769),(1225,118211393167519),(1228,990895282651799685),(1283,12618036868861838114889),(1285,1697926886896574565),(1286,131956831363177),(1287,117658348609669),(1288,1720444885033271358),(1289,1540282755446382614),(1295,13490077833),(1297,3416421),(1298,73753035317191153860919429),(1299,126035128835740070322806825),(1301,3383639),(1302,3416445),(1306,14093884498193834369086),(1316,186922815889428),(1320,3383679),(1323,10671546500),(1329,12819202207),(1334,12987651859855224610848),(1345,1108005919286091926),(1347,968387732828618887),(1351,3416405),(1355,9127903364),(1356,14295474312),(1358,1040449725517078678),(1359,1071983720276877513),(1364,29319919496390568237596692),(1365,118210990080135),(1381,1040455223410835663),(1385,13134545706772720951337),(1395,121510330744989),(1396,1044947826982305928),(1399,139104395829405),(1400,127008694263967),(1401,14093884498192760496175),(1405,4464580493530171154449),(1408,14611532742961077518396),(1409,3449209),(1410,1135011021691519029),(1416,3383655),(1418,77380587593335931865440432),(1419,222105241501740),(1429,115465033918169381509677135),(1433,14429642884),(1438,3121529),(1441,14295408774),(1446,10537205893),(1450,3449175),(1456,99136086640987943144570948),(1465,1139531116677685405),(1473,140750240481341),(1474,131956697178221),(1479,633901471333153050184327495884),(1480,140204578291884),(1481,3514697),(1488,8191322753158381486225),(1496,1031448024021835924),(1515,3481969),(1524,15385147554160190070813),(1525,13208337187766832341039),(1534,108312969494662),(1544,4686035998005518393373),(1545,131956697145449),(1546,954848892909838389),(1553,1098996520874180756),(1559,1026930674324349033),(1564,125357748330601),(1573,14093884496544566927454),(1574,563016480854794300),(1575,572025880273813564),(1592,12685000861),(1596,1144037465621373086),(1601,4685900878472496381983),(1619,4686036011203080994878),(1632,8855464099249048592480),(1643,1085481869137510536),(1647,1040453574143393942),(1653,38387859393790403114426397),(1661,2271904729128305565936462770585606),(1676,1720444883154198590),(1679,14429708424),(1687,127008023134343),(1694,38388007003775638369280070),(1698,1720444885033271343),(1700,33853944789819433645621292),(1703,13490184327),(1712,206716307120229),(1714,1040453574143418569),(1715,74357424376962982666748052),(1718,126457259958377),(1720,208915598286893),(1722,13208337187768711176199),(1724,13134969046239419998249),(1730,905309846831792274),(1731,17247993968),(1744,1040449725718405270),(1745,11879186448),(1756,186923084324932),(1757,139103053660317),(1761,8560329699926614810760),(1764,1035953266741813289),(1777,981902929958609095),(1781,70126110207819738898301060),(1783,8892375589155761168519),(1787,1720444885033402462),(1804,544992736026804256),(1816,206716307038281),(1835,206716307120201),(1837,9933299845),(1846,14093884491596093440062),(1854,140203907219615),(1863,1080990367828877417),(1866,1108003720128938134),(1891,12987016787982039638033),(1907,1108003719927685270),(1909,1098995421161300116),(1919,139102651064477),(1925,1031448024156020871),(1938,1135039063399170237),(1940,127008023060627),(1944,1585320400987086877),(1974,1139543212715376797),(1975,1842018980395655174),(1977,123709689569481),(1983,1711436586065240093),(1984,1711437685778194461),(1985,1711436586065240109),(1987,12986944728737324982289),(1996,139102919499972),(2000,1153061705090981983),(2003,14093884498193632993367),(2027,108202919607636519910301769),(2029,1085491219550249117),(2031,544992736026689568),(2035,12618036865013211799574),(2050,4464580493531580456989),(2051,711654512695975969),(2054,139103053717710),(2057,87421107634308),(2064,1040455223679312073),(2069,123709689569425),(2076,126459139006569),(2077,9371954918371362455710),(2096,12618144951404268740681),(2103,120960574890117),(2105,963883583378350217),(2137,886468435344661454830715985993),(2139,1585336894333050960),(2140,12987079847173117632585),(2150,11363757331797856657444),(2151,14093884496543895789647),(2153,1711436585125765173),(2155,14093884498193834369118),(2156,38388007003775639510040632),(2158,1010270297401734464000242696237),(2159,1711436586065731661),(2160,1697925787183620173),(2163,8117454704923425013893),(2164,13208422760010325221414),(2172,1585329197751713865),(2209,16980090908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x160c18785390199 0x118408283d307b6 0x28b458b8809016e 0x240445b8b9311f2) (w 0xe7400486110e5a 0xb5c7d080ce816f 0x18c23840cd9622 0x27408081bd020e)) (q (w 0x1d143c281131a7a 0x1f8c412800305ca 0x28ac47c8a2d1206 0x1cb44808b9311ee) (w 0x18e1ce80090c22 0xb2204ec53f03ad 0x370a080c2ad060a 0x131a082d0211ee6))) (q (q (w 0xfec1bb41079af2 0x2c5c42b886505c2 0x73c874877e8227 0x3cc07c41218d0a) (w 0x23fc5eb89030fc6 0x644e740f98cf2 0x146028857c8267 0x4de4d0801f133d)) (q (w 0x29443848c831895 0x23e447b90e1145a 0x242f981170e5e 0x346448441178e8a) (w 0x215c8678ad3050e 0x43406890cd013e 0x1f8c3a281a70c0e 0x23e45168a231206)))) (q (q (q (w 0x2439888f714a2 0x1cc451388f8813f 0x49c43a410d8012 0x1bc07641278282) (w 0x26840ec89a280df 0x37aa076c0810bd2 0xecc810801f0e42 0x20407689d513c2)) (q (w 0x269c0048c390bd2 0xd840e68362803f 0x1260a387c30092 0x1f0c1b0851506c5) (w 0x54076caf1028e 0x1ca42d182450012 0x23842a980748283 0x5044d44075840e))) (q (q (w 0x269c4d0801f1346 0x27440408104803f 0x1aac2f48c2f1982 0x462082c0090bfe) (w 0x1aac08289a103a2 0x2a5a082c009003e 0x20478580a900f2 0x277c4e989e91d1e)) (q (w 0x7c35585ff020a 0x8f4136401f8012 0x51c3e1804b06c6 0x3b4582836280f3) (w 0x5404881470f86 0x26b2076c75b0012 0x26a407681058152 0xc3c62740ed9342))))) (q (q (q (q (w 0x2a404889f712a2 0x24076809713e6 0x25e4d189a1003e 0x4144d28a0b0e59) (w 0x244d08097003e 0x25e4d18009011e 0xa14076c0af1289 0x1d40048105133e)) (q (w 0x269c4d08097003e 0x1e44d1401f9346 0x134c28e89a90efa 0x1d4a03ac009003e) (w 0x304c00440798f86 0x12c52b80da812f 0x60410a414192be 0x55402581391686))) (q (q (w 0x5040b880290102 0x267c03a801f0012 0x2400f89a30046 0x122c0138b8e8097) (w 0x26bc61c87ab0d1e 0x9e04b814d0012 0x4cc4d787af014d 0x142447c40758012)) (q (w 0x37c3b0899d0ed2 0x28c4d789a5007e 0x134c01380751352 0x8c02581330076) (w 0x8e00f89a30012 0x9e3d7824d06c5 0xec024c26f0091 0x268c01187190012)))) (q (q (q (w 0x5c4014404b803e 0x12c00481411352 0x12e00f8023001e 0x178a024c7190091) (w 0xe202ac18100aa 0x2ec409c81871e4a 0x36c02a8b430212 0x16944d780270e4a)) (q (w 0x12c02485a30292 0x3c4d180090076 0x8e00f84d30046 0x134c011851d0011) (w 0x191200fc9a7003e 0xecc19d81c50706 0x12a466f402382aa 0xe606489ae804f))) (q (q (w 0x205a024c1cb135d 0x2e4439289a90232 0x4ac08e87c50946 0xd641ae829704fe) (w 0x15fc004872b067a 0x2672025c5cb003e 0x172c00f8539081a 0x395c480804b116e)) (q (w 0xec024899d1352 0x314065404b8012 0x2fc3778ae70312 0x40c139815b016a) (w 0x5fc1a3827d0e4a 0x4ba02ac69d0256 0x24b403d80c3141e 0x1544af85391f0e)))))) (q (q (q (q (q (w 0x26a472b8901116e 0x7c2698347133a 0x26bc08180090b96 0x126024804b18e2) (w 0x115c4af8c3904f1 0x26bc43e8e7d00d2 0x7c269814d028e 0x404a025c0090b96)) (q (w 0x124c5c28b43040e 0x1ec09f895f002e 0x23e44968197145a 0x119c72b8afb1fbe) (w 0x15fc4ce89a90232 0x12c2e5801f0012 0x3582024c049128a 0x1945c28017167a))) (q (q (w 0x2a6401c89451352 0xf14007808102aa 0x26b4004803b0092 0x2404780090076) (w 0x1266a780d68073 0x45426d83cb216d 0x3e1c496807b025e 0x22dc1378a6312be)) (q (w 0x24744908c3916aa 0xd6419a8a11194e 0x7c01c85370012 0x40c4ce81470b96) (w 0x9f41a986d88097 0x15dc839844d0882 0x31c4035869302fe 0x53426989450096)))) (q (q (q (w 0x2cc014404b828e 0x1f1400489451352 0x1df42bf872b0096 0x7c01c80090076) (w 0x6045a1404b8b96 0x295c03d8195025e 0x257c4968207028e 0x313c2f48c390232)) (q (w 0x12c608830f0c42 0x7c01c85370012 0x353c1bc404b8b96 0x2514608862112be) (w 0x12c1e280811532 0x172c00f80390a6e 0x12e004803b135a 0x304407640559342))) (q (q (w 0x154035c0a512be 0x1d601c85cb003e 0x51c0228bfd0b25 0x3b9c4d4811f029a) (w 0x132c4a2900d19d6 0x257c38a8eff099a 0x2945a189ad133a 0x15425481e10182)) (q (w 0x172c00f800900ea 0x8c4d040398072 0x1d8a011c04b0072 0x644d740398502) (w 0x4ea022c0090046 0x21c4ce90b90b4a 0x24045168a51116e 0x2439888f911ee))))) (q (q (q (q (w 0x172c00f80450a6e 0x267a025c023135a 0x28b401c40558046 0xf2c4ce4039951e) (w 0x12c01c88b1216e 0x11406c89ad0e8a 0x15400185cb003e 0xe02a804d0012)) (q (w 0x28ac52483c91425 0x5cc47c88f7151e 0x12e29b80090e62 0x2cac02086af19f5) (w 0x284c85b8fa71a8a 0xe444c88b11236 0x14dc4d687450096 0x36424f800903ce))) (q (q (w 0xf1401cc513133e 0x8c2e5801f0006 0x2aa2001c9a1008a 0x1fc5a69007035a) (w 0x115c0c6895f0a7e 0x2ba41fb8365005e 0x37ac4cf808f038a 0x74404081550766)) (q (w 0xc26980c1008e 0x242e5801f0046 0x2514798895e8007 0x8e0a381cb1cfa) (w 0x2fac2eb8d7503a9 0x1af46b886dd1312 0x4c20890df21a6 0x25ec23380bd16c2)))) (q (q (q (w 0x269c1ce80231352 0x23e45168a230006 0x2e4c47b8b111456 0x23fc5eb8901116e) (w 0x3f9a009c0090e5a 0x36c3b08115189a 0x28ac00989a3007e 0x26bc4ce872d11ee)) (q (w 0x12cc00189a71ada 0x2405180090076 0x268c29c90048027 0x251406f80238012) (w 0x244d7903912be 0x2a640248003001e 0x4e4d080130102 0x28ac40c87851069))) (q (q (w 0x23dc3418d3d05ce 0x267439688eb073a 0x2429b89a71ada 0x1a940a0402f8006) (w 0x7c06d8115133a 0x28c0048013005e 0x1d8400e402f8012 0xf44d4814100ca)) (q (w 0x2a64029801f1346 0x2401d80130092 0x28c0178081078a 0x26ba009c9a10012) (w 0x240018013006e 0x7e00189a6803b 0x1d8c52482c30e61 0x1dd4485888b11ee))))))) (q (q (q (q (q (q (w 0x7c4cf81e7093e 0x1d1400980090a6e 0x4c004851d003a 0x4e4d080090146) (w 0x14fc70c401d815e 0x25144af8197003f 0x26bc040801d1a3e 0xbe0048013002a)) (q (w 0x3bfc039801f12bd 0xbc02381e1014a 0x240098015135e 0xbc0358046803f) (w 0x544d7801f135a 0x2c5200fc0090026 0x141c4d68d870cee 0x257c0cb853f1822))) (q (q (w 0x7468f81ad128a 0x1940408147133e 0x17cc6b69039141a 0x7c2f485ed0bf2) (w 0x240098015135e 0x4da00fc003134e 0x2408284d3050a 0x7c4d1801d128a)) (q (w 0x267401e8a0d0026 0x3dfc4888b031c62 0x41400e8745128a 0x26bc4d3801f1346) (w 0x2400980150006 0xfc4221903a8007 0xecc6b2838320de 0x7603b86448027)))) (q (q (q (w 0x170200fc0a10c89 0x5b401286470496 0x184460830309e2 0x1f8c004800305ca) (w 0xcac20940259206 0x2aac0708025135a 0x4843148def0066 0x1cbc47b8b1114a2)) (q (w 0x138c296800305ca 0x9600483b5024a 0x269a017cc150269 0x31e4017805d004a) (w 0x1bdc375903b001e 0x110c2bc84f9027a 0x54036862907ee 0xed409284e30012))) (q (q (w 0x25140708d84804b 0x257c370810f005a 0x48486b8c4b1cda 0x2c58889030fc6) (w 0xed409284e30a5a 0xb9439788f714a2 0x23c4d480090006 0x944d3800909a6)) (q (w 0x2e0c460400b9346 0x26b486c8061066a 0x1b3c363903b1eda 0xe4c1f88a870d9a) (w 0x2aac07081031bd6 0xcc00389030fc6 0x138c2968c7900da 0xb9439783b5024a))))) (q (q (q (q (w 0x2c00480150006 0xb656989a4804b 0xde0018c2306ca 0x191c4d68d8706a1) (w 0x69c1438f81067e 0xc17289a5128a 0x1bac01b80e10012 0x28b451187e31d2a)) (q (w 0x4b4019890311f2 0x2c4452881210016 0xc172872f11ee 0xed409284e30a5a) (w 0x484012802f0012 0x1cbc47b8a511622 0x14b4036800305ca 0x241da812509c6))) (q (q (w 0x24269808f0d56 0xb40014025934e 0x6dc1fa8365134e 0x1b41da800b004a) (w 0x1cbc47c8a230e56 0x2e004800305ca 0x8b44d691430825 0x3c004895f133e)) (q (w 0x14fc087402582a2 0xb94012895f128a 0x2cca012c0090006 0x11d477383f100ee) (w 0x308c57386eb075a 0xb62548b4309de 0x36ec02d8de303c9 0x2bbc7b688230a16)))) (q (q (q (w 0x267c11689ad046e 0x257c0b186ab005a 0xb9439788f714a2 0xb632380090006) (w 0x267c38a8b431845 0x25147c08229135a 0x4841b28411005a 0x14fc0d38ad3050e)) (q (w 0x288c012895f134a 0x294458888f9145a 0xc172872f11ee 0x437442440258012) (w 0x3e407780e71ede 0x45c47f8bd7021e 0x19e404e800305ca 0x96c58888550086))) (q (q (w 0x294429f8c4b0e96 0xda016c00911ee 0x267c5a1800f0e2a 0x58c08b89ad005a) (w 0x288c01289a912be 0x1cbc47b8a5111f2 0x23c004800305ca 0x2c4d3800909a6)) (q (w 0x2a7c1c9400b9346 0x4f463c844f150e 0x1c092833b06fe 0x439a003c3b30e52) (w 0x187405883f51b76 0x1f5c215864a804b 0x36ec19c83651b72 0x26640be81b30062)))))) (q (q (q (q (q (w 0x24b40d3802b011a 0x26a40f18ec7134a 0x25148a180ff004a 0x58c116810f135a) (w 0x257c4d1899f0a7e 0x294447c8a23151e 0x1cbc48088b711ee 0xecc394800305ca)) (q (w 0x74794800d0026 0x2400a800b000e 0x2e00484d3011e 0x28b40488f7f1289) (w 0xc172872f11f2 0x269a009c00b0012 0x4c4d4895f022e 0x2417289ad0e8a))) (q (q (w 0x23c00580a90006 0x263a012c00909a6 0x78c35089a5170a 0x288c08287450026) (w 0xb9400a872f11f2 0x40847b980090006 0x134c047800b004a 0xc0d4800b8012)) (q (w 0xe144d240138012 0x1c006801d07ea 0x540098f290766 0xc00586070bd2) (w 0x59400f40078012 0x122c2ac82750d52 0x26a400382430f86 0xc00585e90c1a)))) (q (q (q (w 0x165a003c009002a 0x347a005c0071326 0x289427181c107c6 0x102437586f70ace) (w 0xc0558629031a 0x264c0918009002a 0x3e641024013800e 0x2c4a28229133e)) (q (w 0x1c4c980030012 0x2c04f89ac8017 0x26944d38ad306ca 0x4c355800702e2) (w 0xb9439788f91446 0x2e4d180030012 0x6c444480990221 0x1de406386fd025a))) (q (q (w 0x36ec204866b06fa 0xc19588ef16e6 0x1c4c00389930246 0x403438a8106803b) (w 0xf1400184a900ca 0x44a00fc0071326 0x1b7c3718001038e 0x88407981010982)) (q (w 0x744a281ad0976 0x1c0b884d30b4a 0x2c4454789030fc6 0x23fc5eb88f714a2) (w 0x267c1e289a90cf2 0x1cbc47c8a23003e 0x6004800305ca 0x8a435c80f100dd))))) (q (q (q (q (w 0x2b4c2cf823306e6 0x7c4cf8001134a 0x288c48187e3135a 0x23dc5288b1111f2) (w 0xb9439788ff17ae 0x26a433c80090006 0x2e84093800c8003 0x251429688ef0252)) (q (w 0x269c0008f8121ae 0x1c091800b1352 0x23dc52888f9145a 0x2400182e50e5e) (w 0x600484d3011e 0x4c407084bb133d 0x2a746d0849d143e 0x1c09180011e52))) (q (q (w 0xb9439788f9151e 0x142000c0090006 0x2fa409b400b8aba 0x243c0058945020a) (w 0xb9439788f90002 0x1c09184d30006 0x4c6e440018012 0x24001860d1352)) (q (w 0x63450f8ae88017 0x2c3948f290766 0x600080070bd2 0x26bc77f87911289) (w 0x22003c009002a 0x1c005c0010022 0x22dc08289ad1346 0xc172872f1202)))) (q (q (q (w 0x13ca003c95f0012 0x20940de80d31a92 0x45c3ad8a231206 0x29444d380f702c6) (w 0x14fc2078f8711ee 0x28b448088b712be 0xc172872f11f2 0x544d780070e8a)) (q (w 0x46000899d0012 0x40c008805b0271 0x23e45168f81128a 0x544d780070e5e) (w 0x46004800305ca 0x26a400880891345 0x544d78007022e 0x257c004800305ca))) (q (q (w 0x2444a24011934e 0x267c0058be91346 0xc172872f11f2 0x26a400880138012) (w 0xb944af8007022e 0x2400a89af0006 0x7e46114007934e 0x24b42498b430262)) (q (w 0x19e439c827f0516 0x3bfc38a808b1352 0x4144d689a30016 0x23fc5eb89011726) (w 0x26bc00182e50e5e 0x44ce8009002a 0x460038123134e 0x10241b283d91251)))))))) (q (q (q (q (q (q (w 0x1bac0ff8eeb1846 0x40c0988d6700b6 0x23e45168f81128a 0xb9439789011726) (w 0x2400a89af0006 0x1c0918001133a 0x28d200ec4a90022 0x268c4d4855d0172)) (q (w 0x4400e800b0026 0x1cbc47b8a510002 0x544d7800305ca 0x1c09189a70012) (w 0x9c1078130800f 0x34bc5a187291dce 0x19c04140118952 0x3605d8ae7001a))) (q (q (w 0x102400ec3b91251 0x7e09187291506 0x3bac00f879112bd 0x1c5469789451686) (w 0x268c00584a91dfe 0x240445b8105135a 0x1c00182e50e5e 0x7e0048015135e)) (q (w 0x40c0088e5b1665 0x14fc7c38945125a 0x28b42bf800b1f02 0x1cbc48088b711f2) (w 0x26bc003800305ca 0x44ce8009002a 0x4a008c95f003e 0x2382009c01f0112)))) (q (q (q (w 0x2d0c0278bb11142 0x5bc6978acb134a 0xb9439788f90952 0x7c00380090006) (w 0x267a012c0131352 0x4c4d4802500b2 0xc4af80111346 0x544d780070b96)) (q (w 0x7c000899d0012 0x40c00681308023 0x2514541801d1a5e 0x40058f810952) (w 0xb9439788f9145a 0x26bc00387290006 0x48c00f8009002a 0x2bc44d1400b8022))) (q (q (w 0xf1c00380110016 0x600480030002 0x7ba003c0090146 0x1f3c580400b8206) (w 0x18c7c180fa801b 0x1d1447c8a2d0006 0x10bc0cc846e8023 0x2c5c0bd8a6d10da)) (q (w 0x34404f90cd02e2 0x103c0088065034e 0x268c57980dd0a6e 0x23e451689030fc6) (w 0x240445b88f714a2 0x2400182e50e5e 0x1d143be80011342 0x1b9c8304011800e))))) (q (q (q (q (w 0x237c4158689058e 0x1f8c4128063010a 0x37dc6a28a2b1206 0x23dc5288a11066e) (w 0x2400182e50e5e 0x3f6c3b08a268027 0x257c009899d00ca 0x1f0c13580790a5a)) (q (w 0xb9439788f90022 0x1c3ad80090006 0x464d480011342 0x46c37382c7016d) (w 0x42cc50380cf04c6 0x2c4451589030fc6 0xc172872f11ee 0x244d189a1000e))) (q (q (w 0x403489a700ca 0x26940078011135e 0x1b9416340139352 0x46c33b80b71fae) (w 0xcf40668797039e 0x269c009852d0a72 0x2694032800f00d2 0x23dc58889030fc6)) (q (w 0x1c00182e50e5e 0x444d787ad1342 0x400489a31352 0x26c0498cd68027) (w 0x6644968da300fa 0x14e42c18e1908ae 0x1d8408180d512be 0x22dc4ce810d0606)))) (q (q (q (w 0xc172872f1202 0x26a44d080070eb6 0x244d18011135e 0x15a00ac0130002) (w 0x26a400889af0f5a 0x14e47c380231b46 0xb943978901116e 0x244d189a10006)) (q (w 0x35200ac0150002 0x289c18187610206 0x23e4009801512be 0x2400182e50e5e) (w 0x26bc4d480070eb6 0x26bc3d687a10022 0x192008c9a90022 0x1cbc48088b721f2))) (q (q (w 0x24008800305ca 0x44d089a30a72 0x44003800303d6 0x25401040138012) (w 0x3e0429b80f5081e 0x28b447b8a510e8a 0x240445b897b11f2 0x2400182e50e5e)) (q (w 0x1c407e881c802b 0xa240568a570286 0x2e0ef800b0812 0x193c00688330069) (w 0x5c07180e9189a 0x28b44a2876108aa 0x22dc4bd875b11f2 0x19448082f10a6a)))))) (q (q (q (w 0x1cbc25980070022 0x268c004800305ca 0x14b400580011342 0x544d7833d05e2) (w 0x19438c81b9125a 0x2e4c4818825134a 0x1cbc47f8bd71202 0x1c00182e50e56)) (q (w 0x244d180111342 0x7ac009895f0002 0x2400180070022 0x102481582648017) (w 0x26bc07580e50a02 0x268400480290036 0x1b44815400d8002 0x17c4d787af0ac6))) (q (q (w 0x24b400681710216 0x19400787190372 0x44005816f134a 0x209447c80071342) (w 0x2f5c4808b931206 0x4395872f11fe 0x79c004800305ca 0x192003c0010012)) (q (w 0x2400386070c22 0x44d0400b8006 0x17ec3088038801b 0x240058003000e) (w 0x644d7800d0002 0x428e80090016 0x280090016 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2570541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1013,Z4165,Z1013,Z1013⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2659⟩,⟨⟨(R u76 Z187 76),Z3668,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1188,Z2049,Z2815⟩,⟨⟨(R u76 Z497 76),Z3863,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1496,Z2356,(R u121 Z2941 121)⟩,⟨⟨Z761,Z4027,Z761,Z761⟩,Z1752,Z2444,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3509,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1938 101),Z2681⟩,⟨⟨Z317,Z3733,Z317,Z317⟩,(R u96 Z1223 96),(R u57 Z2070 57),(R Z2853 u117 117)⟩,⟨⟨(R u76 Z543 76),Z3885,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1537 96),Z2376,(R u121 Z3027 121)⟩,⟨⟨Z894,(R (R Z4055 u27 27) u91 91),Z894,Z894⟩,Z1775,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3293⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z2697⟩,⟨⟨Z377,Z3773,Z377,Z377⟩,Z1299,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2888⟩,⟨⟨Z645,Z3943,Z645,Z645⟩,(R u96 Z1582 96),Z2394,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z929,Z4114,Z929,Z929⟩,(R Z1814 u97 97),Z2589,(R u96 Z3309 96)⟩⟩,⟨⟨⟨Z157,Z3632,Z157,Z157⟩,(R u21 Z1141 21),Z2022,Z2791⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,Z1339,(R Z2217 u108 108),(R u57 Z2925 57)⟩,⟨⟨Z714,Z3969,Z714,Z714⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2417,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z983 u81 81) u91 91),Z4137,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,Z1847,Z2643,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3473,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2663⟩,⟨⟨Z262,Z3694,Z262,Z262⟩,Z1195,Z2053,(R Z2829 u53 53)⟩,⟨⟨(R u76 Z501 76),Z3872,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1510,Z2362,(R u121 Z2945 121)⟩,⟨⟨Z768,Z4033,Z768,Z768⟩,Z1756,(R (R Z2459 u46 46) u64 64),Z3245⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),Z1957,Z2685⟩,⟨⟨Z333,Z3754,Z333,Z333⟩,(R u96 Z1228 96),(R u121 Z2093 121),(R Z2858 u117 117)⟩,⟨⟨Z556,Z3900,Z556,Z556⟩,(R u96 Z1541 96),Z2380,(R u121 Z3039 121)⟩,⟨⟨Z899,(R (R Z4061 u27 27) u91 91),Z899,Z899⟩,(R Z1788 u33 33),Z2551,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2764⟩,⟨⟨(R Z404 u80 80),Z3778,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1311 u58 58),(R Z2165 u108 108),Z2898⟩,⟨⟨(R Z665 u69 69),Z3950,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1589 96),Z2400,(R u57 Z3112 57)⟩,⟨⟨(R Z934 u81 81),Z4120,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1822,Z2593,Z3318⟩⟩,⟨⟨⟨Z174,Z3644,Z174,Z174⟩,(R u85 Z1156 85),Z2029,Z2795⟩,⟨⟨Z476,Z3827,Z476,Z476⟩,(R u21 Z1449 21),(R Z2221 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z719 u80 80),Z3973,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1724,Z2424,Z3193⟩,⟨⟨Z989,Z4141,Z989,Z989⟩,Z1856,Z2647,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1031,(R u37 Z1911 37),Z2667⟩,⟨⟨Z286,Z3712,Z286,Z286⟩,Z1214,Z2057,Z2838⟩,⟨⟨Z505,Z3876,Z505,Z505⟩,Z1520,Z2368,(R u121 Z2976 121)⟩,⟨⟨(R Z774 u80 80),Z4042,(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1762 u97 97),(R Z2482 u108 108),Z3258⟩⟩,⟨⟨⟨Z87,Z3525,Z87,Z87⟩,Z1076,(R u37 Z1961 37),Z2689⟩,⟨⟨Z343,Z3759,Z343,Z343⟩,(R (R Z1256 u17 17) u27 27),(R u121 Z2106 121),Z2872⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z3907,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1546,Z2385,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z920,Z4103,Z920,Z920⟩,Z1798,(R Z2563 u58 58),Z3301⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u101 Z1999 101),Z2768⟩,⟨⟨(R u1 Z414 1),Z3784,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1319,(R Z2169 u108 108),Z2906⟩,⟨⟨Z671,Z3954,Z671,Z671⟩,(R u96 Z1634 96),Z2408,(R u121 Z3132 121)⟩,⟨⟨Z946,Z4125,Z946,Z946⟩,Z1831,Z2610,Z3323⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3652,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1166 85),Z2035,(R Z2802 u117 117)⟩,⟨⟨(R Z480 u12 12),Z3833,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1462 21),(R Z2299 u46 46),(R u121 Z2933 121)⟩,⟨⟨Z724,Z3979,Z724,Z724⟩,Z1729,Z2428,Z3205⟩,⟨⟨Z994,Z4147,Z994,Z994⟩,(R Z1866 u108 108),Z2651,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u101 Z1934 101),Z2677⟩,⟨⟨Z293,Z3718,Z293,Z293⟩,(R u96 Z1219 96),Z2062,Z2842⟩,⟨⟨Z530,Z3881,Z530,Z530⟩,(R u96 Z1529 96),Z2372,(R u121 Z2980 121)⟩,⟨⟨Z786,Z4048,Z786,Z786⟩,Z1771,(R (R Z2486 u80 80) u108 108),Z3262⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u37 Z1972 37),Z2693⟩,⟨⟨(R Z349 u69 69),Z3763,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,(R (R Z2139 u44 44) u46 46),Z2882⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z3915,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z1573,Z2389,(R Z3100 u92 92)⟩,⟨⟨Z925,Z4110,Z925,Z925⟩,Z1808,Z2580,(R u96 Z3305 96)⟩⟩,⟨⟨⟨Z139,Z3610,Z139,Z139⟩,(R u21 Z1130 21),Z2016,(R Z2776 u53 53)⟩,⟨⟨(R u65 Z443 65),Z3810,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1335 u92 92),(R (R Z2194 u44 44) u59 59),Z2910⟩,⟨⟨(R Z694 u46 46),Z3960,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2413,(R u121 Z3144 121)⟩,⟨⟨Z968,Z4131,Z968,Z968⟩,(R Z1842 u44 44),(R Z2619 u59 59),Z3330⟩⟩,⟨⟨⟨Z183,Z3658,Z183,Z183⟩,(R u85 Z1170 85),Z2045,Z2811⟩,⟨⟨Z491,Z3859,Z491,Z491⟩,(R u85 Z1487 85),(R u101 Z2317 101),(R u121 Z2937 121)⟩,⟨⟨Z731,Z4022,Z731,Z731⟩,(R Z1737 u33 33),Z2432,Z3209⟩,⟨⟨Z1006,Z4153,Z1006,Z1006⟩,(R Z1870 u108 108),Z2655,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1014,Z4166,Z1014,Z1014⟩,(R u101 Z1889 101),Z2660⟩,⟨⟨Z190,Z3670,Z190,Z190⟩,Z1189,Z2050,Z2823⟩,⟨⟨(R u76 Z498 76),Z3864,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1500,Z2358,(R u121 Z2942 121)⟩,⟨⟨Z763,Z4030,Z763,Z763⟩,Z1753,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u101 Z1939 101),Z2682⟩,⟨⟨(R Z326 u5 5),Z3735,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1225 96),(R u57 Z2074 57),(R Z2854 u117 117)⟩,⟨⟨(R u76 Z545 76),Z3886,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 Z1538 96),Z2377,(R u121 Z3028 121)⟩,⟨⟨Z896,(R (R Z4056 u27 27) u91 91),Z896,Z896⟩,Z1782,(R u121 Z2516 121),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u101 Z1986 101),Z2698⟩,⟨⟨(R Z400 u80 80),Z3774,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1300,Z2150,Z2889⟩,⟨⟨Z647,Z3944,Z647,Z647⟩,(R u96 Z1583 96),Z2395,Z3105⟩,⟨⟨(R Z930 u81 81),Z4115,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1817 u97 97),Z2590,(R u96 Z3310 96)⟩⟩,⟨⟨⟨Z160,Z3635,Z160,Z160⟩,(R u21 Z1142 21),Z2023,Z2792⟩,⟨⟨Z465,Z3824,Z465,Z465⟩,(R Z1340 u92 92),(R Z2218 u108 108),(R u57 Z2926 57)⟩,⟨⟨Z715,Z3970,Z715,Z715⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2418,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z984 u81 81) u91 91),Z4138,(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,Z1848,Z2644,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3475,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1905,Z2664⟩,⟨⟨(R Z270 u5 5),Z3707,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1201,Z2054,(R Z2830 u53 53)⟩,⟨⟨Z502,Z3873,Z502,Z502⟩,Z1517,Z2365,(R u121 Z2973 121)⟩,⟨⟨(R Z771 u80 80),(R (R Z4034 u27 27) u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1758,(R (R Z2460 u44 44) u64 64),Z3246⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),Z1958,Z2686⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,Z1231,(R u121 Z2096 121),Z2859⟩,⟨⟨(R Z564 u91 91),Z3901,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u96 Z1542 96),Z2381,Z3052⟩,⟨⟨Z901,(R (R Z4062 u27 27) u91 91),Z901,Z901⟩,(R Z1791 u33 33),Z2553,Z3298⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2765⟩,⟨⟨(R Z405 u80 80),Z3780,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1312 u58 58),(R Z2166 u108 108),Z2900⟩,⟨⟨(R Z668 u69 69),Z3951,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1595,Z2401,(R u57 Z3117 57)⟩,⟨⟨Z936,Z4121,Z936,Z936⟩,Z1824,Z2594,Z3319⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3645,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1157 85),Z2030,Z2796⟩,⟨⟨Z477,Z3828,Z477,Z477⟩,(R u21 Z1452 21),Z2222,(R u121 Z2930 121)⟩,⟨⟨(R Z720 u80 80),Z3974,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1726,Z2425,Z3198⟩,⟨⟨Z990,Z4144,Z990,Z990⟩,Z1860,Z2648,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3493,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1034,(R u37 Z1912 37),Z2674⟩,⟨⟨Z287,Z3713,Z287,Z287⟩,Z1215,Z2058,Z2839⟩,⟨⟨Z510,Z3877,Z510,Z510⟩,(R Z1521 u32 32),Z2369,(R u121 Z2977 121)⟩,⟨⟨(R Z775 u80 80),Z4043,(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z1763 u97 97),(R (R Z2483 u80 80) u108 108),Z3259⟩⟩,⟨⟨⟨Z88,Z3539,Z88,Z88⟩,(R u21 Z1077 21),(R u37 Z1969 37),Z2690⟩,⟨⟨Z344,Z3760,Z344,Z344⟩,(R u121 Z1268 121),Z2117,Z2875⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z3909,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1551,Z2386,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z922,Z4105,Z922,Z922⟩,Z1799,(R Z2565 u58 58),Z3302⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3603,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z2769⟩,⟨⟨(R u1 Z420 1),Z3786,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1331,Z2170,Z2907⟩,⟨⟨Z674,Z3957,Z674,Z674⟩,(R u96 Z1636 96),Z2409,(R u121 Z3137 121)⟩,⟨⟨Z955,Z4126,Z955,Z955⟩,(R Z1839 u44 44),(R Z2615 u59 59),Z3325⟩⟩,⟨⟨⟨Z180,Z3653,Z180,Z180⟩,(R u85 Z1167 85),Z2042,(R Z2803 u117 117)⟩,⟨⟨(R u76 Z486 76),Z3835,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1470,(R u101 Z2304 101),(R u121 Z2934 121)⟩,⟨⟨Z727,Z3980,Z727,Z727⟩,Z1732,Z2429,Z3206⟩,⟨⟨Z995,Z4150,Z995,Z995⟩,Z1867,Z2652,Z3418⟩⟩⟩,⟨⟨⟨⟨Z61,Z3501,Z61,Z61⟩,(R Z1039 u92 92),(R u101 Z1935 101),Z2678⟩,⟨⟨(R Z294 u69 69),Z3719,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1220,Z2063,Z2849⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z3882,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,(R u96 Z1530 96),Z2373,(R u121 Z2981 121)⟩,⟨⟨Z792,Z4049,Z792,Z792⟩,Z1772,(R (R Z2487 u80 80) u108 108),Z3263⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3560,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1083 21),(R u37 Z1973 37),Z2694⟩,⟨⟨(R Z352 u69 69),Z3764,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1293,(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z618,Z3916,Z618,Z618⟩,(R (R Z1574 u27 27) u32 32),Z2390,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z926,Z4111,Z926,Z926⟩,Z1809,Z2583,(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z141,Z3612,Z141,Z141⟩,(R u21 Z1131 21),Z2017,(R Z2777 u53 53)⟩,⟨⟨(R u65 Z447 65),Z3816,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1336 u92 92),(R (R Z2195 u44 44) u59 59),Z2911⟩,⟨⟨(R Z696 u46 46),Z3963,(R Z696 u46 46),(R Z696 u46 46)⟩,(R u96 (R Z1654 u92 92) 96),Z2414,Z3158⟩,⟨⟨Z969,Z4132,Z969,Z969⟩,(R Z1843 u44 44),Z2630,Z3331⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3661,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1171 85),Z2046,Z2812⟩,⟨⟨Z492,Z3860,Z492,Z492⟩,(R u85 Z1488 85),(R u101 Z2320 101),(R u121 Z2938 121)⟩,⟨⟨Z734,Z4024,Z734,Z734⟩,Z1749,Z2433,Z3210⟩,⟨⟨Z1007,Z4162,Z1007,Z1007⟩,(R u37 Z1873 37),Z2656,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3467,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z1015,Z4167,Z1015,Z1015⟩,(R u101 Z1891 101),Z2661⟩,⟨⟨Z247,Z3680,Z247,Z247⟩,Z1192,Z2051,Z2824⟩,⟨⟨(R u76 Z499 76),Z3866,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1506,Z2359,(R u121 Z2943 121)⟩,⟨⟨Z766,Z4031,Z766,Z766⟩,Z1754,(R (R Z2457 u44 44) u46 46),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3515,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1050 21),(R u101 Z1940 101),Z2683⟩,⟨⟨Z331,Z3737,Z331,Z331⟩,(R u96 Z1226 96),(R u57 Z2076 57),(R Z2855 u117 117)⟩,⟨⟨(R u76 Z547 76),Z3896,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1539 96),Z2378,(R u121 Z3036 121)⟩,⟨⟨Z897,(R (R Z4057 u27 27) u91 91),Z897,Z897⟩,Z1785,Z2541,Z3295⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),(R u101 Z1987 101),Z2699⟩,⟨⟨(R Z401 u80 80),Z3775,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1305,Z2161,Z2892⟩,⟨⟨Z648,(R (R Z3945 u27 27) u91 91),Z648,Z648⟩,(R u96 Z1587 96),Z2398,(R u57 Z3106 57)⟩,⟨⟨(R Z931 u81 81),Z4116,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1818,Z2591,Z3311⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3639,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1144 21),Z2025,Z2793⟩,⟨⟨Z466,Z3825,Z466,Z466⟩,Z1409,(R Z2219 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z716,Z3971,Z716,Z716⟩,Z1712,Z2420,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z4139,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z1850,Z2645,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3488,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1027,(R u37 Z1906 37),Z2665⟩,⟨⟨Z284,Z3708,Z284,Z284⟩,(R Z1206 u32 32),Z2055,(R Z2832 u53 53)⟩,⟨⟨Z503,Z3874,Z503,Z503⟩,Z1518,Z2366,(R u121 Z2974 121)⟩,⟨⟨(R Z772 u80 80),Z4038,(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1760 u97 97),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3247⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z2687⟩,⟨⟨Z335,Z3757,Z335,Z335⟩,(R u57 Z1242 57),(R u121 Z2100 121),Z2862⟩,⟨⟨(R u76 Z593 76),(R (R Z3902 u27 27) u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1544,Z2382,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z904 u17 17),(R (R Z4063 u27 27) u91 91),(R Z904 u17 17),(R Z904 u17 17)⟩,Z1796,Z2560,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3598,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2766⟩,⟨⟨Z406,Z3782,Z406,Z406⟩,(R Z1313 u58 58),(R Z2167 u108 108),Z2902⟩,⟨⟨(R Z669 u69 69),Z3952,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1599,Z2402,(R u57 Z3118 57)⟩,⟨⟨Z942,Z4122,Z942,Z942⟩,Z1825,Z2600,Z3321⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3647,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1158 85),Z2031,Z2797⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,(R u21 Z1456 21),Z2276,(R u121 Z2931 121)⟩,⟨⟨(R Z721 u80 80),Z3977,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1727,Z2426,Z3199⟩,⟨⟨Z991,Z4145,Z991,Z991⟩,Z1863,Z2649,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3495,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1036 u92 92),(R u101 Z1932 101),Z2675⟩,⟨⟨Z288,Z3715,Z288,Z288⟩,(R u96 Z1216 96),Z2060,Z2840⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,(R Z1524 u32 32),Z2370,(R u121 Z2978 121)⟩,⟨⟨Z779,Z4046,Z779,Z779⟩,Z1765,(R (R Z2484 u80 80) u108 108),Z3260⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u37 Z1970 37),Z2691⟩,⟨⟨Z346,Z3761,Z346,Z346⟩,(R u121 Z1271 121),Z2126,(R Z2880 u64 64)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3910,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1553,Z2387,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z923,Z4106,Z923,Z923⟩,Z1800,(R Z2567 u58 58),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3604,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,Z2009,Z2770⟩,⟨⟨(R u65 Z434 65),Z3787,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1332,(R (R Z2191 u44 44) u59 59),Z2908⟩,⟨⟨Z677,Z3958,Z677,Z677⟩,(R u96 Z1641 96),Z2411,(R u121 Z3138 121)⟩,⟨⟨(R (R Z957 u17 17) u27 27),Z4129,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,(R Z1840 u44 44),(R Z2616 u59 59),Z3327⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3654,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1168 85),Z2043,(R Z2804 u117 117)⟩,⟨⟨(R u76 Z488 76),Z3854,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1475 85),(R u101 Z2311 101),(R u121 Z2935 121)⟩,⟨⟨Z728,Z4017,Z728,Z728⟩,(R Z1734 u33 33),Z2430,Z3207⟩,⟨⟨Z997,Z4151,Z997,Z997⟩,(R Z1868 u108 108),Z2653,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),(R u101 Z1936 101),Z2679⟩,⟨⟨(R Z296 u69 69),Z3721,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,Z2064,Z2850⟩,⟨⟨(R u76 Z539 76),Z3883,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1533,Z2374,(R u121 Z2982 121)⟩,⟨⟨(R (R Z798 u12 12) u32 32),(R (R Z4053 u27 27) u91 91),(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1773,Z2488,Z3291⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3561,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1084 21),(R u37 Z1974 37),Z2695⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,Z1294,(R (R Z2141 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨Z621,Z3917,Z621,Z621⟩,(R (R Z1576 u27 27) u32 32),Z2391,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z927,Z4112,Z927,Z927⟩,Z1811,Z2586,Z3307⟩⟩,⟨⟨⟨Z148,Z3613,Z148,Z148⟩,(R u21 Z1133 21),Z2019,(R Z2778 u53 53)⟩,⟨⟨(R u65 Z450 65),Z3817,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1337 u92 92),(R Z2196 u59 59),(R u57 Z2923 57)⟩,⟨⟨(R Z697 u46 46),Z3964,(R Z697 u46 46),(R Z697 u46 46)⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2415,Z3167⟩,⟨⟨Z972,Z4133,Z972,Z972⟩,(R Z1844 u44 44),Z2641,Z3333⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3663,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1180,Z2047,Z2813⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,(R u85 Z1490 85),(R u101 Z2322 101),(R u121 Z2939 121)⟩,⟨⟨Z742,Z4025,Z742,Z742⟩,Z1750,Z2434,Z3211⟩,⟨⟨Z1011,Z4163,Z1011,Z1011⟩,(R u37 Z1875 37),Z2657,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1016,(R u101 Z1895 101),Z2662⟩,⟨⟨Z261,Z3689,Z261,Z261⟩,Z1194,Z2052,(R Z2827 u53 53)⟩,⟨⟨(R u76 Z500 76),Z3868,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1507,Z2361,(R u121 Z2944 121)⟩,⟨⟨Z767,Z4032,Z767,Z767⟩,Z1755,(R (R (R Z2458 u44 44) u46 46) u64 64),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1941 101),Z2684⟩,⟨⟨Z332,Z3752,Z332,Z332⟩,Z1227,(R u57 Z2080 57),(R Z2856 u117 117)⟩,⟨⟨Z551,Z3897,Z551,Z551⟩,(R u96 Z1540 96),Z2379,(R u121 Z3037 121)⟩,⟨⟨Z898,(R (R Z4058 u27 27) u91 91),Z898,Z898⟩,(R Z1787 u33 33),Z2547,Z3296⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u101 Z1988 101),Z2753⟩,⟨⟨(R Z403 u80 80),Z3776,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1310 u58 58),(R Z2164 u108 108),Z2897⟩,⟨⟨Z650,Z3949,Z650,Z650⟩,(R u96 Z1588 96),Z2399,(R u57 Z3111 57)⟩,⟨⟨(R Z932 u81 81),Z4117,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1819,Z2592,Z3317⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3641,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1154,Z2028,Z2794⟩,⟨⟨Z469,Z3826,Z469,Z469⟩,Z1447,(R Z2220 u108 108),(R u57 Z2928 57)⟩,⟨⟨(R Z718 u80 80),Z3972,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1723,Z2421,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z988 u81 81) u91 91),Z4140,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,Z1854,Z2646,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3489,Z35,Z35⟩,Z1028,(R u37 Z1908 37),Z2666⟩,⟨⟨Z285,Z3710,Z285,Z285⟩,(R u96 Z1213 96),Z2056,Z2837⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,Z1519,Z2367,(R u121 Z2975 121)⟩,⟨⟨(R Z773 u80 80),Z4041,(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1761 u97 97),Z2475,Z3257⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1960 37),Z2688⟩,⟨⟨Z336,Z3758,Z336,Z336⟩,(R u57 Z1245 57),(R u121 Z2102 121),Z2865⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3906,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1545,Z2383,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z908 u17 17),(R (R Z4064 u27 27) u91 91),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1797,(R Z2562 u58 58),(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z2767⟩,⟨⟨(R u1 Z408 1),Z3783,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1314 u58 58),Z2168,Z2904⟩,⟨⟨(R Z670 u69 69),Z3953,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1605 u91 91),Z2406,(R Z3129 u53 53)⟩,⟨⟨Z943,Z4123,Z943,Z943⟩,Z1830,Z2607,Z3322⟩⟩,⟨⟨⟨Z177,Z3651,Z177,Z177⟩,(R u85 Z1159 85),Z2034,(R Z2801 u117 117)⟩,⟨⟨Z479,Z3830,Z479,Z479⟩,(R u21 Z1461 21),(R u37 Z2290 37),(R u121 Z2932 121)⟩,⟨⟨(R Z723 u80 80),Z3978,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1728,Z2427,Z3204⟩,⟨⟨Z992,Z4146,Z992,Z992⟩,(R Z1865 u108 108),Z2650,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),(R u101 Z1933 101),Z2676⟩,⟨⟨Z291,Z3716,Z291,Z291⟩,(R u96 Z1217 96),Z2061,Z2841⟩,⟨⟨Z525,Z3880,Z525,Z525⟩,(R u96 Z1527 96),Z2371,(R u121 Z2979 121)⟩,⟨⟨Z781,Z4047,Z781,Z781⟩,Z1770,(R Z2485 u80 80),Z3261⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u37 Z1971 37),Z2692⟩,⟨⟨(R Z347 u69 69),Z3762,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 Z1280 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2881 u64 64)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z3914,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1569,Z2388,(R Z3099 u108 108)⟩,⟨⟨Z924,Z4107,Z924,Z924⟩,Z1801,Z2579,Z3304⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3608,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2011,Z2771⟩,⟨⟨(R u65 Z437 65),Z3789,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1333,(R (R Z2193 u44 44) u59 59),Z2909⟩,⟨⟨Z683,Z3959,Z683,Z683⟩,(R u96 Z1647 96),Z2412,(R u121 Z3143 121)⟩,⟨⟨(R (R Z962 u17 17) u27 27),Z4130,(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,Z1841,(R Z2618 u59 59),Z3328⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3656,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1169 85),Z2044,Z2806⟩,⟨⟨(R u76 Z489 76),Z3858,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1481 85),(R u101 Z2313 101),(R u121 Z2936 121)⟩,⟨⟨Z730,(R (R Z4018 u27 27) u91 91),Z730,Z730⟩,(R Z1735 u33 33),Z2431,Z3208⟩,⟨⟨Z1000,Z4152,Z1000,Z1000⟩,(R Z1869 u108 108),Z2654,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),(R u101 Z1937 101),Z2680⟩,⟨⟨(R Z298 u69 69),Z3722,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1222 96),(R u57 Z2067 57),Z2852⟩,⟨⟨(R u76 Z542 76),Z3884,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1536,Z2375,(R u121 Z3026 121)⟩,⟨⟨Z883,(R (R Z4054 u27 27) u91 91),Z883,Z883⟩,Z1774,(R u57 Z2490 57),Z3292⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z1983,Z2696⟩,⟨⟨Z376,Z3769,Z376,Z376⟩,Z1296,(R (R Z2142 u46 46) u58 58),Z2886⟩,⟨⟨Z622,Z3940,Z622,Z622⟩,(R (R Z1578 u27 27) u32 32),Z2392,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z928,Z4113,Z928,Z928⟩,(R Z1813 u97 97),Z2588,(R u96 Z3308 96)⟩⟩,⟨⟨⟨Z151,Z3620,Z151,Z151⟩,(R u21 Z1140 21),Z2020,Z2790⟩,⟨⟨Z455,Z3821,Z455,Z455⟩,(R Z1338 u92 92),Z2214,(R u57 Z2924 57)⟩,⟨⟨Z705,(R (R Z3965 u27 27) u91 91),Z705,Z705⟩,(R u96 (R Z1656 u80 80) 96),Z2416,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z981,Z4134,Z981,Z981⟩,Z1845,Z2642,Z3335⟩⟩,⟨⟨⟨Z186,Z3665,Z186,Z186⟩,Z1182,Z2048,Z2814⟩,⟨⟨(R u76 Z496 76),Z3862,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1493 85),Z2325,(R u121 Z2940 121)⟩,⟨⟨Z745,Z4026,Z745,Z745⟩,Z1751,Z2435,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z1012,Z4164,Z1012,Z1012⟩,(R u37 Z1879 37),Z2658,Z3454⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
